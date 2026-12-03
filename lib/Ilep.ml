(* GaussQE: Gaussian quantifier elimination over integer linear systems. *)

(* ILEP Algorithm 1 (Chistikov, Mansutti, Starchak, ICALP 2024,
   arXiv:2407.07083), with the branch witnesses that let a caller recover
   the values of the eliminated variables from a model of the projected
   formula.

   The algorithm works over {!constr}: a linear constraint on {!param}s, where
   everything the algorithm does not eliminate is a parameter. T5 uses [Var]
   and [Pow2] only; T6 adds [Mod] for the remainders [(x mod k^y)]. [Ir] is
   consulted at the boundary only: {!constrs_of_ir} in, {!constrs_to_ir} out. *)

open Ir

module NondeterministicMonad = struct
  let return = Seq.return
  let bind m f = Seq.flat_map f m
  let ( let* ) = bind
end

(* ------------------------------------------------------------------ *)
(* Parametric terms                                                    *)
(* ------------------------------------------------------------------ *)

(** What the algorithm refuses to eliminate: a linear variable, [base ** x],
    or (T6) [x mod base ** y]. Coefficients live in the enclosing {!poly}. *)
type param =
  | Var of string
  | Pow2 of string
  | Mod of string * string

(** A linear combination of parameters with integer coefficients: the shape of
    the [tau] in a pivot [a * x + tau = c]. *)
type poly = (param, Z.t) Map.t

(** Values known for parameters. A parameter that is absent is unknown. *)
type values = (param, Z.t) Map.t

(** The relation of a constraint. Shared with [Ir], so the constructors are the
    ones [open Ir] brings in. *)
type rel = Ir.rel

(** One constraint: [rel (poly) rhs], meaning [poly = rhs], [poly <= rhs],
    [poly <> rhs], or [poly = rhs (mod d)]. *)
type constr =
  { rel : rel
  ; poly : poly
  ; rhs : Z.t
  }

let param_of_atom = function
  | Ir.Var name -> Var name
  | Ir.Pow2 name -> Pow2 name
;;

let atom_of_param = function
  | Var name -> Some (Ir.Var name)
  | Pow2 name -> Some (Ir.Pow2 name)
  | Mod _ -> None
;;

let poly_of_ir (p : Ir.polynom) : poly =
  Map.fold p ~init:Map.empty ~f:(fun ~key ~data acc ->
    Map.set acc ~key:(param_of_atom key) ~data)
;;

(* [None] when a [Mod] term occurs: it has no [Ir.atom], so the constraint
   cannot leave this module. Unreachable until T6. *)
let poly_to_ir (p : poly) : Ir.polynom option =
  Map.fold p ~init:(Some Map.empty : Ir.polynom option) ~f:(fun ~key ~data acc ->
    match acc with
    | None -> None
    | Some acc ->
      (match atom_of_param key with
       | None -> None
       | Some atom -> Some (Map.set acc ~key:atom ~data)))
;;

let constr_of_ir : Ir.t -> constr option = function
  | Ir.Rel (rel, p, rhs) -> Some { rel; poly = poly_of_ir p; rhs }
  | _ -> None
;;

(* [True] carries no constraint, so it is dropped rather than rejected. *)
let constrs_of_ir (conjs : Ir.t list) : constr list option =
  let rec loop acc = function
    | [] -> Some (List.rev acc)
    | Ir.True :: tl -> loop acc tl
    | ir :: tl ->
      (match constr_of_ir ir with
       | None -> None
       | Some constr -> loop (constr :: acc) tl)
  in
  loop [] conjs
;;

let constr_to_ir (constr : constr) : Ir.t option =
  Option.map (fun poly -> Ir.Rel (constr.rel, poly, constr.rhs)) (poly_to_ir constr.poly)
;;

let constrs_to_ir (conjs : constr list) : Ir.t option =
  let rec loop acc = function
    | [] -> Some (land_ (List.rev acc))
    | constr :: tl ->
      (match constr_to_ir constr with
       | None -> None
       | Some ir -> loop (ir :: acc) tl)
  in
  loop [] conjs
;;

(* [subst] as the pivot recovery builds it: names to values. *)
let values_of_names (subst : (string, Z.t) Map.t) : values =
  Map.fold subst ~init:Map.empty ~f:(fun ~key ~data acc ->
    Map.set acc ~key:(Var key) ~data)
;;

(* ------------------------------------------------------------------ *)
(* Slacks, residues                                                   *)
(* ------------------------------------------------------------------ *)

let get_mod_phi_of_system (conj : constr list) =
  List.fold_left
    (fun acc constr ->
      match constr.rel with
      | Div d -> Z.lcm acc d
      | _ -> acc)
    Z.one
    conj
;;

let first_n_numbers z =
  let rec aux i () = if Z.geq i z then Seq.Nil else Seq.Cons (i, aux Z.(i + one)) in
  aux Z.zero
;;

let coeff_of_var varname (p : poly) =
  match Map.find p (Var varname) with
  | Some coeff -> coeff
  | None -> Z.zero
;;

let find_var_and_coeff varname (constr : constr) =
  match constr.rel with
  | Eq ->
    begin match Map.find constr.poly (Var varname) with
    | None -> None
    | Some z when Z.equal z Z.zero -> None
    | Some coeff -> Some (coeff, Map.remove constr.poly (Var varname), constr.rhs)
    end
  | _ -> None
;;

let var_exists varname conj =
  List.exists (fun constr -> not (Z.equal (coeff_of_var varname constr.poly) Z.zero)) conj
;;

let residue_guessable varname conj =
  let appears = ref false in
  let ok =
    List.for_all
      (fun constr ->
        match constr.rel with
        | Div _ ->
          if not (Z.equal (coeff_of_var varname constr.poly) Z.zero) then appears := true;
          true
        | _ -> Z.equal (coeff_of_var varname constr.poly) Z.zero)
      conj
  in
  ok && !appears
;;

let slack_vars_in_poly =
  let has_slack = String.starts_with ~prefix:slack_prefix in
  let check_atom ~key ~data acc =
    match key with
    | Var s when has_slack s -> s :: acc
    | Var _ | Pow2 _ | Mod _ -> acc
  in
  Map.fold ~init:[] ~f:check_atom
;;

(* ------------------------------------------------------------------ *)
(* Constraint arithmetic                                              *)
(* ------------------------------------------------------------------ *)

let apply_operation_to_constraint op (constr : constr) =
  { rel =
      (match constr.rel with
       | Div d -> Div (Z.abs (op d))
       | rel -> rel)
  ; poly = Map.map ~f:op constr.poly
  ; rhs = op constr.rhs
  }
;;

let multiply_constraint_by_int coeff = apply_operation_to_constraint (Z.mul coeff)

let divide_constraint_by_int d (constr : constr) : constr option =
  let d = Z.abs d in
  let exact x = Z.equal (Z.rem x d) Z.zero in
  let modulus_ok =
    match constr.rel with
    | Div m -> exact m
    | _ -> true
  in
  if
    (not modulus_ok)
    || not (exact constr.rhs)
    || Map.exists ~f:(fun x -> not (exact x)) constr.poly
  then None
  else
    Some
      { rel =
          (match constr.rel with
           | Div m -> Div Z.(m / d)
           | rel -> rel)
      ; poly = Map.map ~f:(fun x -> Z.div x d) constr.poly
      ; rhs = Z.div constr.rhs d
      }
;;

let divide_system_by_int d (conj : constr list) : constr list =
  let d = Z.abs d in
  if Z.equal d Z.one
  then conj
  else (
    let divided = List.map (divide_constraint_by_int d) conj in
    if List.for_all Option.is_some divided then List.filter_map Fun.id divided else conj)
;;

let substitute_vigorous_constraint varname coeff (tau_poly, tau_const) (constr : constr) =
  match Map.find constr.poly (Var varname) with
  | None -> constr
  | Some b when not (Z.equal (Z.rem b coeff) Z.zero) -> constr
  | Some b ->
    let factor = Z.div b coeff in
    let poly' =
      Map.fold tau_poly ~init:(Map.remove constr.poly (Var varname)) ~f:(fun ~key ~data acc ->
        let d = Z.(data * -factor) in
        match Map.find acc key with
        | None -> if Z.equal d Z.zero then acc else Map.set acc ~key ~data:d
        | Some e ->
          let s = Z.(e + d) in
          if Z.equal s Z.zero then Map.remove acc key else Map.set acc ~key ~data:s)
    in
    { constr with poly = poly'; rhs = Z.(constr.rhs - (factor * tau_const)) }
;;

(* ------------------------------------------------------------------ *)
(* Witnesses                                                          *)
(* ------------------------------------------------------------------ *)

type pivot =
  { var : string
  ; coeff : Z.t
  ; tau : poly
  ; rhs : Z.t
  }

type witness =
  { pivots : pivot list
  ; slacks : (string, Z.t) Map.t
  ; residues : (string, Z.t) Map.t
  ; conj : constr list
  }

type origin =
  | Input_eq
  | Slack_eq
  | Derived
;;

let divide_tagged_system_by_int d (conj : (origin * constr) list)
  : (origin * constr) list
  =
  let d = Z.abs d in
  if Z.equal d Z.one
  then conj
  else (
    let divided = List.map (fun (o, c) -> o, divide_constraint_by_int d c) conj in
    if List.for_all (fun (_, c) -> Option.is_some c) divided
    then List.filter_map (fun (o, c) -> Option.map (fun c -> o, c) c) divided
    else conj)
;;

let eliminate_one_var conj varname subst p l =
  let open NondeterministicMonad in
  let var = name varname in
  let candidates =
    List.filter_map
      (fun ((_, constr) as tagged) ->
         match find_var_and_coeff var constr with
         | None -> None
         | Some (coeff, tau, const) -> Some (tagged, coeff, tau, const))
      conj
  in
  match candidates with
  | [] -> return (conj, subst, p, l, None)
  | _ ->
    (* Remark 8: when an input equality contains [x], the pivot is one of
       them, so this step does not branch. *)
    let inputs = List.filter (fun ((o, _), _, _, _) -> o = Input_eq) candidates in
    let choices =
      match inputs with
      | first :: _ -> Seq.return first
      | [] -> List.to_seq candidates
    in
    let* _tagged, coeff, tau, const = choices in
    let pivot = { var; coeff; tau; rhs = const } in
    let p = l in
    let l = coeff in
    let slacks =
      slack_vars_in_poly tau |> List.filter (fun key -> not (Map.mem subst key))
    in
    let mod_phi = get_mod_phi_of_system (List.map snd conj) in
    let possible_vals = first_n_numbers Z.(Z.abs coeff * mod_phi) in
    let* subst =
      if slacks = []
      then return subst
      else begin
        let rec loop acc = function
          | [] -> return acc
          | key :: xs ->
            let* data = possible_vals in
            let acc = Map.set acc ~key ~data in
            loop acc xs
        in
        loop subst slacks
      end
    in
    let conj =
      conj
      |> List.map (fun (o, constr) ->
        ( o
        , multiply_constraint_by_int coeff constr
          |> substitute_vigorous_constraint var coeff (tau, const) ))
      |> divide_tagged_system_by_int p
      |> fun x -> (Derived, { rel = Div (Z.abs coeff); poly = tau; rhs = const }) :: x
    in
    return (conj, subst, p, l, Some pivot)
;;

let subst_constr subst (constr : constr) : constr =
  let poly', rhs' =
    Map.fold subst ~init:(constr.poly, constr.rhs) ~f:(fun ~key ~data (acc_poly, acc_rhs) ->
      match Map.find acc_poly (Var key) with
      | None -> acc_poly, acc_rhs
      | Some coeff -> Map.remove acc_poly (Var key), Z.(acc_rhs - (coeff * data)))
  in
  { constr with poly = poly'; rhs = rhs' }
;;

(* [Pow2 k] is [base ** k]. An exponent this large is not a value any model
   carries, and computing it would only burn memory, so such an atom is read as
   not ground instead. *)
let max_eval_exponent = 4096

let eval_poly (subst : values) (p : poly) : Z.t option =
  let leaf = function
    | Var key -> Map.find subst (Var key)
    | Pow2 key ->
      (match Map.find subst (Var key) with
       | Some e when Z.geq e Z.zero && Z.leq e (Z.of_int max_eval_exponent) ->
         Some (Z.pow (Z.of_int !Config.base) (Z.to_int e))
       | Some _ | None -> None)
    | Mod _ ->
      (* T6 evaluates remainders; T5 never builds one. *)
      None
  in
  Map.fold
    p
    ~init:(Some Z.zero : Z.t option)
    ~f:(fun ~key ~data acc ->
      match acc with
      | None -> None
      | Some acc ->
        (match leaf key with
         | None -> None
         | Some value -> Some Z.(acc + (data * value))))
;;

let eval_constr (subst : values) (constr : constr) : bool option =
  match eval_poly subst constr.poly with
  | None -> None
  | Some value ->
    (match constr.rel with
     | Eq -> Some (Z.equal value constr.rhs)
     | Neq -> Some (not (Z.equal value constr.rhs))
     | Leq -> Some (Z.leq value constr.rhs)
     | Div d ->
       (* [poly = rhs (mod d)], so the residue of [poly - rhs] is what counts. *)
       if Z.equal d Z.zero
       then Some (Z.equal value constr.rhs)
       else Some (Z.equal (Z.rem (Z.sub value constr.rhs) d) Z.zero))
;;

let eval_ground_system (subst : values) (conj : constr list) : bool option =
  (* [Some false] as soon as one conjunct fails, [Some true] only if all hold. *)
  let rec loop unknown = function
    | [] -> if unknown then None else Some true
    | constr :: tl ->
      (match eval_constr subst constr with
       | Some false -> Some false
       | Some true -> loop unknown tl
       | None -> loop true tl)
  in
  loop false conj
;;

let is_gauss_system (conj : constr list) =
  List.for_all (fun constr -> match constr.rel with Div _ -> false | _ -> true) conj
;;

(* Every branch carries the record of the eliminations that produced it. *)
let eliminate_flat_system_witnesses (conj_list : constr list) (elim_vars : atom list)
  : witness Seq.t
  =
  let open NondeterministicMonad in
  let introduce_slacks conjs =
    let gensym = Utils.gensym in
    List.map
      (fun (constr : constr) ->
        match constr.rel with
        | Leq ->
          let y = gensym ~prefix:slack_prefix () in
          let poly = Map.set constr.poly ~key:(Var y) ~data:Z.one in
          Slack_eq, { rel = Eq; poly; rhs = constr.rhs }
        | _ -> Input_eq, constr)
      conjs
  in
  let conj_list = introduce_slacks conj_list in
  let rec eliminate_all subst conj p l pivots = function
    | [] -> return (conj, subst, List.rev pivots)
    | h :: tl ->
      let* conj, subst, p, l, pivot = eliminate_one_var conj h subst p l in
      let pivots =
        match pivot with
        | None -> pivots
        | Some pivot -> pivot :: pivots
      in
      eliminate_all subst conj p l pivots tl
  in
  let* branch, subst, pivots =
    eliminate_all Map.empty conj_list Z.one Z.one [] elim_vars
  in
  let branch = List.map snd branch in
  (* Lines 16-18: an equality left with an unassigned slack becomes the
     corresponding non-strict inequality. *)
  let branch =
    List.map
      (fun (constr : constr) ->
        match constr.rel with
        | Eq ->
          (match
             slack_vars_in_poly constr.poly
             |> List.find_opt (fun x -> not (Map.mem subst x))
           with
           | Some varname ->
             let poly' = Map.remove constr.poly (Var varname) in
             if Z.gt (coeff_of_var varname constr.poly) Z.zero
             then { rel = Leq; poly = poly'; rhs = constr.rhs }
             else
               { rel = Leq
               ; poly = Map.map poly' ~f:Z.neg
               ; rhs = Z.neg constr.rhs
               }
           | None -> constr)
        | _ -> constr)
      branch
  in
  let branch = List.map (subst_constr subst) branch in
  let mod_phi = get_mod_phi_of_system branch in
  let possible_vals = first_n_numbers mod_phi in
  (* Lines 19-21: a residue for every eliminated variable that still occurs. *)
  let rec loop env phi = function
    | [] -> return env
    | Ir.Var key :: tl when residue_guessable key phi ->
      let* data = possible_vals in
      let env = Map.set env ~key ~data in
      loop env phi tl
    | _ :: tl -> loop env phi tl
  in
  let helper_filter (constr : constr) =
    match constr.rel with
    | Div o when Z.equal (Z.abs o) Z.one -> false
    | _ -> true
  in
  let* env = loop Map.empty branch elim_vars in
  let conj = branch |> List.map (subst_constr env) |> List.filter helper_filter in
  return { pivots; slacks = subst; residues = env; conj }
;;

let eliminate_linear_atoms_witnesses (conjs : constr list) (elim_vars : atom list)
  : witness Seq.t
  =
  if is_gauss_system conjs
  then eliminate_flat_system_witnesses conjs elim_vars
  else
    Seq.return { pivots = []; slacks = Map.empty; residues = Map.empty; conj = conjs }
;;

let eliminate_linear_atoms_branches (conjs : constr list) (elim_vars : atom list) =
  Seq.map
    (fun (w : witness) -> w.conj)
    (eliminate_linear_atoms_witnesses conjs elim_vars)
;;

let conjuncts_of = function
  | Land conjs -> Some conjs
  | True -> Some []
  | Rel (_, _, _) as rel -> Some [ rel ]
  | _ -> None
;;

let eliminate_existence_quantifier_branches (ir : t) : constr list Seq.t option =
  match ir with
  | Exists (elim_vars, body) ->
    (match conjuncts_of body with
     | Some conjs ->
       (match constrs_of_ir conjs with
        | Some conjs when is_gauss_system conjs ->
          Some (eliminate_linear_atoms_branches conjs elim_vars)
        | Some _ | None -> None)
     | None -> None)
  | _ -> None
;;

let branches_to_formula (branches : constr list Seq.t) =
  let rec loop acc branches =
    match branches () with
    | Seq.Nil -> lor_ acc
    | Seq.Cons (branch, branches) ->
      (match constrs_to_ir branch with
       | None -> loop acc branches
       | Some ir ->
         (match simpl ir with
          | True -> True
          | Lnot True -> loop acc branches
          | branch -> loop (branch :: acc) branches))
  in
  loop [] branches
;;

let eliminate_existence_quantifier : t -> t =
  fun ir ->
  match eliminate_existence_quantifier_branches ir with
  | None -> ir
  | Some branches -> branches_to_formula branches
;;

let branches_to_formula_with_witnesses (branches : witness Seq.t) : t * witness list =
  let rec loop acc ws branches =
    match branches () with
    | Seq.Nil -> lor_ acc, List.rev ws
    | Seq.Cons (w, branches) ->
      (match constrs_to_ir w.conj with
       | None -> loop acc ws branches
       | Some ir ->
         (match simpl ir with
          | True -> True, [ w ]
          | Lnot True -> loop acc ws branches
          | branch -> loop (branch :: acc) (w :: ws) branches))
  in
  loop [] [] branches
;;

let eliminate_linear_atoms (conjs : constr list) (atoms : atom list) : t =
  branches_to_formula (eliminate_linear_atoms_branches conjs atoms)
;;

let eliminate_linear_atoms_with_witnesses (conjs : constr list) (atoms : atom list)
  : t * witness list
  =
  branches_to_formula_with_witnesses (eliminate_linear_atoms_witnesses conjs atoms)
;;

let simpl_quantifiers ir =
  let rec aux = function
    | Exists (atoms, x) ->
      let nonlin, lin = split_non_linear_parts x in
      let elim_atoms = List.filter (fun a -> List.mem a lin) atoms in
      let keep_atoms = List.filter (fun a -> List.mem a nonlin) atoms in
      if elim_atoms = []
      then exists atoms (aux x)
      else
        (match conjuncts_of x with
         | Some conjs ->
           (match constrs_of_ir conjs with
            | Some conjs when is_gauss_system conjs ->
              let dnf = eliminate_existence_quantifier (Exists (elim_atoms, x)) in
              if keep_atoms = [] then dnf else exists keep_atoms dnf
            | Some _ | None -> exists atoms (aux x))
         | None -> exists atoms (aux x))
    | Lnot x -> lnot (aux x)
    | Land x -> land_ (List.map aux x)
    | Lor x -> lor_ (List.map aux x)
    | t -> t
  in
  aux ir
;;

let linear_fv ir =
  let _, lin = split_non_linear_parts ir in
  let free = collect_free ir in
  List.filter (fun a -> Set.mem free a) lin
;;

let eliminate_free_vars (ir : t) =
  let rec aux = function
    | Lor xs -> lor_ (List.map aux xs)
    | Land conjs ->
      (match linear_fv (land_ conjs) with
       | atoms ->
         (match constrs_of_ir conjs with
          | Some conv when is_gauss_system conv -> eliminate_linear_atoms conv atoms
          | Some _ | None -> ir))
    | Rel (_, _, _) as r ->
      (match linear_fv r with
       | [] -> r
       | atoms ->
         (match constrs_of_ir [ r ] with
          | Some conv -> eliminate_linear_atoms conv atoms
          | None -> r))
    (* Projection is existential: it cannot descend below a negation. *)
    | Lnot _ -> ir
    | t -> t
  in
  aux ir
;;

let simpl_free_vars ir = eliminate_free_vars (simpl_quantifiers ir)

let simpl_quantifiers_with_witnesses (ir : t) : t * witness list =
  match ir with
  | Exists (atoms, x) ->
    let nonlin, lin = split_non_linear_parts x in
    let elim_atoms = List.filter (fun a -> List.mem a lin) atoms in
    let keep_atoms = List.filter (fun a -> List.mem a nonlin) atoms in
    (match elim_atoms, conjuncts_of x with
     | _ :: _, Some conjs ->
       (match constrs_of_ir conjs with
        | Some conv when is_gauss_system conv ->
          let ir, ws = eliminate_linear_atoms_with_witnesses conv elim_atoms in
          (if keep_atoms = [] then ir else exists keep_atoms ir), ws
        | Some _ | None -> simpl_quantifiers ir, [])
     | [], _ | _, None -> simpl_quantifiers ir, [])
  | _ -> simpl_quantifiers ir, []
;;

let rec simpl_free_vars_with_witnesses (ir : t) : t * witness list =
  match simpl_quantifiers ir with
  | Lor xs ->
    let ys = List.map simpl_free_vars_with_witnesses xs in
    lor_ (List.map fst ys), List.concat_map snd ys
  | Land conjs as ir ->
    (match linear_fv (land_ conjs) with
     | [] -> eliminate_free_vars ir, []
     | atoms ->
       (match constrs_of_ir conjs with
        | Some conv when is_gauss_system conv ->
          eliminate_linear_atoms_with_witnesses conv atoms
        | Some _ | None -> ir, []))
  | Rel (_, _, _) as r ->
    (match linear_fv r with
     | [] -> r, []
     | atoms ->
       (match constrs_of_ir [ r ] with
        | Some conv -> eliminate_linear_atoms_with_witnesses conv atoms
        | None -> r, []))
  | ir -> eliminate_free_vars ir, []
;;

let%test_module "gaussqe (Ilep)" =
  (module struct
    let poly l = Map.of_alist_exn (List.map (fun (k, v) -> k, Z.of_int v) l)
    let irpoly l = Map.of_alist_exn (List.map (fun (k, v) -> k, Z.of_int v) l)
    let constr rel p rhs = { rel; poly = p; rhs = Z.of_int rhs }
    let show ir = Format.printf "%a@." pp (simpl ir)
    let show_raw ir = Format.printf "%a@." pp ir

    let pp_poly fmt (p : poly) =
      Format.fprintf
        fmt
        "%a"
        (Format.pp_print_list
           ~pp_sep:(fun fmt () -> Format.fprintf fmt " + ")
           (fun fmt (key, coeff) ->
              let name = match key with Var s -> s | Pow2 s -> "2^" ^ s | Mod (a, b) -> a ^ "%2^" ^ b in
              Format.fprintf fmt "%s*%s" (Z.to_string coeff) name))
        (Map.to_alist p)
    ;;

    let%expect_test "coeff_of_var" =
      let ph = poly [ Var "x", 2; Var "y", 1 ] in
      List.iter
        (fun v -> Format.printf "%s@." (Z.to_string (coeff_of_var v ph)))
        [ "y"; "x"; "z" ];
      [%expect
        {|
        1
        2
        0
        |}]
    ;;

    let%expect_test "var_exists" =
      let ph =
        [ constr Eq (poly [ Var "x", 2; Var "y", 1 ]) 1
        ; constr Eq (poly [ Var "x", 1; Var "y", 2; Var "z", 1 ]) 3
        ; constr Eq (poly [ Var "y", 1; Var "z", 2 ]) 3
        ]
      in
      List.iter (fun v -> Format.printf "%b@." (var_exists v ph)) [ "y"; "x"; "z"; "q" ];
      [%expect
        {|
        true
        true
        true
        false
        |}]
    ;;

    let%expect_test "find_var_and_coeff" =
      let ph =
        [ constr Eq (poly [ Var "x", 2; Var "y", 1 ]) 1
        ; constr Eq (poly [ Var "x", 1; Var "y", 2; Var "z", 1 ]) 3
        ; constr Eq (poly [ Var "y", 1; Var "z", 2 ]) 3
        ]
      in
      List.iter
        (fun c ->
           match find_var_and_coeff "y" c with
           | Some (coeff, tau, const) ->
             Format.printf
               "coeff=%s tau=(%a) const=%s@."
               (Z.to_string coeff)
               pp_poly
               tau
               (Z.to_string const)
           | None -> Format.printf "None@.")
        ph;
      [%expect {|
        coeff=1 tau=(2*x) const=1
        coeff=2 tau=(1*x + 1*z) const=3
        coeff=1 tau=(2*z) const=3
        |}]
    ;;

    let%expect_test "slack_vars_in_poly" =
      let show_slacks p =
        Format.printf
          "[%a]@."
          (Format.pp_print_list ~pp_sep:Format.pp_print_space Format.pp_print_string)
          (slack_vars_in_poly p)
      in
      show_slacks (poly [ Var "x", 2; Var "y", 1; Var "_slack_1", 1 ]);
      show_slacks (poly [ Var "x", 2; Var "y", 1; Var "_slack_2", 1 ]);
      show_slacks (poly [ Var "x", 2; Var "y", 1 ]);
      [%expect
        {|
        [_slack_1]
        [_slack_2]
        []
        |}]
    ;;

    let%expect_test "divide_constraint_by_int" =
      let show_opt = function
        | Some constr ->
          (match constr_to_ir constr with
           | Some ir -> show_raw ir
           | None -> Format.printf "None@.")
        | None -> Format.printf "None@."
      in
      (* 2 | (4z - 6) *)
      show_opt
        (divide_constraint_by_int
           (Z.of_int 2)
           (constr (Div (Z.of_int 4)) (poly [ Var "z", 2 ]) (-6)));
      (* (4x - 6 = 0) / 2 *)
      show_opt
        (divide_constraint_by_int (Z.of_int 2) (constr Eq (poly [ Var "x", 4 ]) (-6)));
      (* (4x - 6 = 0) / 3 : not exact, so nothing is divided *)
      show_opt
        (divide_constraint_by_int (Z.of_int 3) (constr Eq (poly [ Var "x", 4 ]) (-6)));
      [%expect {|
        (1z =(mod 2) -3)
        (2x = -3)
        None
        |}]
    ;;

    let%expect_test "bound_ok" =
      let atoms = [ Ir.Var "x0"; Ir.Var "x1" ] in
      let conj =
        land_
          [ Rel (Eq, irpoly [ Ir.Var "x0", -1; Ir.Var "x1", -1 ], Z.of_int (-22))
          ; Rel (Eq, irpoly [ Ir.Var "x0", -4; Ir.Var "x1", -3 ], Z.of_int (-76))
          ]
      in
      Format.printf "%b@." (bound_ok atoms conj (Z.of_int 4));
      Format.printf "%b@." (bound_ok atoms conj (Z.of_int 3));
      [%expect
        {|
        true
        false
        |}]
    ;;

    let%expect_test "simpl_quantifiers: one var" =
      show
        (simpl_quantifiers
           (exists
              [ Ir.Var "x0" ]
              (land_
                 [ Rel (Eq, irpoly [ Ir.Var "x0", -1 ], Z.of_int (-55))
                 ; Rel (Eq, irpoly [ Ir.Var "x0", 4; Ir.Var "x1", -1 ], Z.of_int 217)
                 ])));
      [%expect {| (1x1 = 3) |}]
    ;;

    let%expect_test "simpl_quantifiers: two vars, unique solution" =
      show
        (simpl_quantifiers
           (exists
              [ Ir.Var "x0"; Ir.Var "x1" ]
              (land_
                 [ Rel (Eq, irpoly [ Ir.Var "x0", -1; Ir.Var "x1", -1 ], Z.of_int (-22))
                 ; Rel (Eq, irpoly [ Ir.Var "x0", -4; Ir.Var "x1", -3 ], Z.of_int (-76))
                 ])));
      [%expect {| true |}]
    ;;

    let%expect_test "simpl_quantifiers: positive pivot" =
      show
        (simpl_quantifiers
           (exists
              [ Ir.Var "x0" ]
              (land_
                 [ Rel (Eq, irpoly [ Ir.Var "x0", 1 ], Z.of_int 6)
                 ; Rel (Eq, irpoly [ Ir.Var "x0", -4; Ir.Var "x1", 1 ], Z.of_int 29)
                 ])));
      [%expect {| (1x1 = 53) |}]
    ;;

    let%expect_test "simpl_quantifiers: free var on rhs" =
      show
        (simpl_quantifiers
           (exists
              [ Ir.Var "x0"; Ir.Var "x1" ]
              (land_
                 [ Rel (Eq, irpoly [ Ir.Var "x0", 2; Ir.Var "x1", 3 ], Z.of_int 1)
                 ; Rel (Eq, irpoly [ Ir.Var "x0", 5; Ir.Var "x1", 7; Ir.Var "z", -1 ], Z.zero)
                 ])));
      [%expect {| true |}]
    ;;

    let%expect_test "qelim eliminates purely-linear vars, keeps exponents" =
      let ir =
        exists
          [ Ir.Var "x3"; Ir.Var "x4" ]
          (land_
             [ Rel (Eq, irpoly [ Ir.Var "x3", 1; Ir.Pow2 "x1", 1 ], Z.of_int 5)
             ; Rel (Leq, irpoly [ Ir.Var "x4", 1; Ir.Pow2 "x2", 1 ], Z.of_int 10)
             ; Rel (Leq, irpoly [ Ir.Var "x3", 1; Ir.Var "x4", 1 ], Z.of_int 3)
             ])
      in
      Format.printf "%a@." pp (simpl_quantifiers ir);
      [%expect {| ((1pow2(x1) + 1pow2(x2) <= 12) | (-1pow2(x1) + -1pow2(x2) <= -12)) |}]
    ;;

    let%expect_test "a non-system under a binder keeps the binder" =
      let ir =
        exists
          [ Ir.Var "x" ]
          (land_
             [ Rel (Eq, irpoly [ Ir.Var "x", 1; Ir.Var "y", 1 ], Z.of_int 2)
             ; lor_
                 [ Rel (Eq, irpoly [ Ir.Var "x", 1 ], Z.of_int 0)
                 ; Rel (Eq, irpoly [ Ir.Var "y", 1 ], Z.of_int 2)
                 ]
             ])
      in
      Format.printf "%a@." pp (simpl_quantifiers ir);
      [%expect {| (exists (x) ((1x + 1y = 2) & ((1x = 0) | (1y = 2)))) |}]
    ;;

    let%expect_test "eval_ground" =
      let subst = values_of_names (Map.of_alist_exn [ "x", Z.of_int 3; "y", Z.of_int (-1) ]) in
      let decide constr =
        match eval_constr subst constr with
        | Some true -> "true"
        | Some false -> "false"
        | None -> "unknown"
      in
      let cases =
        (* A congruence is [poly = rhs (mod d)], so [poly - rhs] is what divides. *)
        [ constr (Div (Z.of_int 2)) (poly [ Var "x", 1 ]) 7
        ; constr (Div (Z.of_int 2)) (poly [ Var "x", 1 ]) 6
        ; constr Eq (poly [ Var "x", 1 ]) 3
        ; constr Neq (poly [ Var "x", 1 ]) 3
        ; constr Leq (poly [ Var "x", 1 ]) 2
          (* Degenerate constraints that [simpl] cannot decide on its own. *)
        ; constr Eq Map.empty 0
        ; constr Eq Map.empty 5
        ; constr (Div Z.zero) Map.empty 0
        ; constr (Div Z.zero) (poly [ Var "x", 1 ]) 3
        ; constr (Div Z.zero) (poly [ Var "x", 1 ]) 2
          (* [Pow2 k] is [base ** k]; a negative exponent is left undecided. *)
        ; constr Eq (poly [ Pow2 "x", 1 ]) (Z.to_int (Z.pow (Z.of_int !Config.base) 3))
        ; constr Eq (poly [ Pow2 "y", 1 ]) 0
          (* Not ground: a variable the substitution does not bind. *)
        ; constr Eq (poly [ Var "z", 1 ]) 0
        ]
      in
      List.iteri (fun i c -> Format.printf "case %d: %s@." (i + 1) (decide c)) cases;
      [%expect {|
        case 1: true
        case 2: false
        case 3: true
        case 4: false
        case 5: false
        case 6: true
        case 7: false
        case 8: true
        case 9: true
        case 10: false
        case 11: true
        case 12: unknown
        case 13: unknown
        |}]
    ;;

    let%expect_test "a conjunction with a disjunct is not a gauss system" =
      let conjs_ir =
        [ Rel (Eq, irpoly [ Ir.Var "x", 2; Ir.Var "y", -1 ], Z.of_int 3)
        ; lor_
            [ Rel (Eq, irpoly [ Ir.Var "x", 1 ], Z.of_int 0)
            ; Rel (Leq, irpoly [ Ir.Pow2 "z", 1 ], Z.of_int 1)
            ]
        ]
      in
      let ir, ws =
        match constrs_of_ir conjs_ir with
        | None -> land_ conjs_ir, []
        | Some conv ->
          eliminate_linear_atoms_with_witnesses conv [ Ir.Var "x" ]
      in
      Format.printf "%a@.witnesses=%d@." pp ir (List.length ws);
      List.iter
        (fun (w : witness) ->
           Format.printf
             "pivots=%d slacks=%d residues=%d conj=%d@."
             (List.length w.pivots)
             (Map.length w.slacks)
             (Map.length w.residues)
             (List.length w.conj))
        ws;
      [%expect {|
        ((2x + -1y = 3) & ((1x = 0) | (1pow2(z) <= 1)))
        witnesses=0
        |}]
    ;;
  end)
;;
