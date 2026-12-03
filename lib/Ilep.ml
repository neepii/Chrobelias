(* GaussQE: Gaussian quantifier elimination over integer linear systems. *)

(* ILEP Algorithm 1 (Chistikov, Mansutti, Starchak, ICALP 2024,
   arXiv:2407.07083), with the branch witnesses that let a caller recover
   the values of the eliminated variables from a model of the projected
   formula. The term type is still [Ir]'s; T5 migrates it to the parametric
   type described in lib/Ilep.mli. *)

open Ir

module NondeterministicMonad = struct
  let return = Seq.return
  let bind m f = Seq.flat_map f m
  let ( let* ) = bind
end

let get_mod_phi_of_system =
  List.fold_left
    (fun acc -> function
       | Rel (Div d, _, _) -> Z.lcm acc d
       | _ -> acc)
    Z.one
;;

let first_n_numbers z =
  let rec aux i () = if Z.geq i z then Seq.Nil else Seq.Cons (i, aux Z.(i + one)) in
  aux Z.zero
;;

let coeff_of_var varname (poly : polynom) =
  match Map.find poly varname with
  | Some coeff -> coeff
  | None -> Z.zero
;;

let find_var_and_coeff varname = function
  | Rel (Eq, poly, c) ->
    begin match Map.find poly varname with
    | None -> None
    | Some z when z = Z.zero -> None
    | Some coeff -> Some (coeff, Map.remove poly varname, c)
    end
  | _ -> None
;;

let var_exists varname conj =
  List.exists
    (function
      | Rel (rel, poly, c) -> coeff_of_var varname poly <> Z.zero
      | _ -> false)
    conj
;;

let residue_guessable varname conj =
  let appears = ref false in
  let ok =
    List.for_all
      (function
        | Rel (Div _, poly, _) ->
          if coeff_of_var varname poly <> Z.zero then appears := true;
          true
        | Rel (_, poly, _) -> coeff_of_var varname poly = Z.zero
        | _ -> true)
      conj
  in
  ok && !appears
;;


let slack_vars_in_poly =
  let has_slack = String.starts_with ~prefix:slack_prefix in
  let check_atom ~key ~data acc =
    match key with
    | Var s when has_slack s -> s :: acc
    | Var _ | Pow2 _ -> acc
  in
  Map.fold ~init:[] ~f:check_atom
;;

let apply_operation_to_constraint op = function
  | Rel (Div d, poly, c) -> Rel (Div (Z.abs (op d)), Map.map ~f:op poly, op c)
  | Rel (rel, poly, c) -> Rel (rel, Map.map ~f:op poly, op c)
  | t -> t
;;

let multiply_constraint_by_int coeff = apply_operation_to_constraint (Z.mul coeff)

let divide_constraint_by_int d (ir : t) : t option =
  let d = Z.abs d in
  let exact x = Z.equal (Z.rem x d) Z.zero in
  match ir with
  | Rel (rel, poly, c) ->
    let modulus_ok =
      match rel with
      | Div m -> exact m
      | Leq | Eq | Neq -> true
    in
    if (not modulus_ok) || (not (exact c)) || Map.exists ~f:(fun x -> not (exact x)) poly
    then None
    else
      Some
        (Rel
           ( (match rel with
              | Div m -> Div Z.(m / d)
              | rel -> rel)
           , Map.map ~f:(fun x -> Z.div x d) poly
           , Z.div c d ))
  | t -> Some t
;;

let divide_system_by_int d (conj : t list) : t list =
  let d = Z.abs d in
  if Z.equal d Z.one
  then conj
  else (
    let divided = List.map (divide_constraint_by_int d) conj in
    if List.for_all Option.is_some divided then List.filter_map Fun.id divided else conj)
;;

let substitute_vigorous_constraint varname coeff (tau_poly, tau_const) = function
  | Rel (rel, poly, c) as constr ->
    begin match Map.find poly varname with
    | None -> constr
    | Some b when not (Z.equal (Z.rem b coeff) Z.zero) -> constr
    | Some b ->
      let factor = Z.div b coeff in
      let poly' =
        Map.fold tau_poly ~init:(Map.remove poly varname) ~f:(fun ~key ~data acc ->
          let d = Z.(data * -factor) in
          match Map.find acc key with
          | None -> if Z.equal d Z.zero then acc else Map.set acc ~key ~data:d
          | Some e ->
            let s = Z.(e + d) in
            if Z.equal s Z.zero then Map.remove acc key else Map.set acc ~key ~data:s)
      in
      Rel (rel, poly', Z.(c - (factor * tau_const)))
    end
  | t -> t
;;

type pivot =
  { var : string
  ; coeff : Z.t
  ; tau : polynom
  ; rhs : Z.t
  }

type witness =
  { pivots : pivot list
  ; slacks : (string, Z.t) Map.t
  ; residues : (string, Z.t) Map.t
  ; conj : t list
  }

type origin =
  | Input_eq
  | Slack_eq
  | Derived
;;

let divide_tagged_system_by_int d (conj : (origin * t) list) : (origin * t) list =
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
  let candidates =
    List.filter_map
      (fun ((_, constr) as tagged) ->
         match find_var_and_coeff varname constr with
         | None -> None
         | Some (coeff, tau, const) -> Some (tagged, coeff, tau, const))
      conj
  in
  match candidates with
  | [] -> return (conj, subst, p, l, None)
  | _ ->
    let inputs =
      List.filter (fun ((o, _), _, _, _) -> o = Input_eq) candidates
    in
    let choices =
      match inputs with
      | first :: _ -> Seq.return first
      | [] -> List.to_seq candidates
    in
    let* _tagged, coeff, tau, const = choices in
    let pivot = { var = name varname; coeff; tau; rhs = const } in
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
          |> substitute_vigorous_constraint varname coeff (tau, const) ))
      |> divide_tagged_system_by_int p
      |> fun x -> (Derived, Rel (Div (Z.abs coeff), tau, const)) :: x
    in
    return (conj, subst, p, l, Some pivot)
;;

let subst_ir subst (ir : t) : t =
  let subst_poly poly (c : Z.t) : polynom * Z.t =
    Map.fold subst ~init:(poly, c) ~f:(fun ~key ~data (acc_poly, acc_c) ->
      match Map.find acc_poly (Var key) with
      | None -> acc_poly, acc_c
      | Some coeff -> Map.remove acc_poly (Var key), Z.(acc_c - (coeff * data)))
  in
  match ir with
  | Rel (rel, poly, c) ->
    let poly', c' = subst_poly poly c in
    Rel (rel, poly', c')
  | ir -> ir
;;

(* [Pow2 k] is [base ** k] in the IR (see [Me.eia_of_ir]). An exponent this
   large is not a value any model carries, and computing it would only burn
   memory, so such an atom is read as not ground instead. *)
let max_eval_exponent = 4096

let eval_polynom (subst : (string, Z.t) Map.t) (poly : polynom) : Z.t option =
  let leaf = function
    | Var key -> Map.find subst key
    | Pow2 key ->
      (match Map.find subst key with
       | Some e when Z.geq e Z.zero && Z.leq e (Z.of_int max_eval_exponent) ->
         Some (Z.pow (Z.of_int !Config.base) (Z.to_int e))
       | Some _ | None -> None)
  in
  Map.fold
    poly
    ~init:(Some Z.zero : Z.t option)
    ~f:(fun ~key ~data acc ->
      match acc with
      | None -> None
      | Some acc ->
        (match leaf key with
         | None -> None
         | Some value -> Some Z.(acc + (data * value))))
;;

let rec eval_ground (subst : (string, Z.t) Map.t) (ir : t) : bool option =
  match ir with
  | True -> Some true
  | Lnot ir -> Option.map (fun b -> not b) (eval_ground subst ir)
  | Land irs -> eval_ground_system subst irs
  | Lor irs ->
    let rec loop unknown = function
      | [] -> if unknown then None else Some false
      | ir :: tl ->
        (match eval_ground subst ir with
         | Some true -> Some true
         | Some false -> loop unknown tl
         | None -> loop true tl)
    in
    loop false irs
  | Rel (rel, poly, c) ->
    (match eval_polynom subst poly with
     | None -> None
     | Some value ->
       (match rel with
        | Eq -> Some (Z.equal value c)
        | Neq -> Some (not (Z.equal value c))
        | Leq -> Some (Z.leq value c)
        | Div d ->
          (* [poly = c (mod d)], so the residue of [poly - c] is what counts. *)
          if Z.equal d Z.zero
          then Some (Z.equal value c)
          else Some (Z.equal (Z.rem (Z.sub value c) d) Z.zero)))
  | _ -> None

and eval_ground_system (subst : (string, Z.t) Map.t) (conj : t list) : bool option =
  (* [Some false] as soon as one conjunct fails, [Some true] only if all hold. *)
  let rec loop unknown = function
    | [] -> if unknown then None else Some true
    | ir :: tl ->
      (match eval_ground subst ir with
       | Some false -> Some false
       | Some true -> loop unknown tl
       | None -> loop true tl)
  in
  loop false conj
;;

let is_gauss_system conjs =
  List.for_all
    (function
      | Rel (Div _, _, _) -> false
      | Rel _ | True -> true
      | _ -> false)
    conjs
;;

(* Every branch carries the record of the eliminations that produced it. *)
let eliminate_flat_system_witnesses (conjs : t list) (elim_vars : atom list)
  : witness Seq.t
  =
  let open NondeterministicMonad in
  let introduce_slacks conjs =
    let gensym = Utils.gensym in
    List.map
      (function
        | Rel (Leq, poly, c) ->
          let y = gensym ~prefix:slack_prefix () in
          let poly' = Map.set poly ~key:(Var y) ~data:Z.one in
          Slack_eq, Rel (Eq, poly', c)
        | (Rel (_, _, _) as constr) -> Input_eq, constr
        | other -> Input_eq, other)
      conjs
  in
  let conj_list = introduce_slacks conjs in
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
  let branch =
    List.map
      (function
        | Rel (Eq, poly, rhs) as t -> begin
          slack_vars_in_poly poly
          |> List.find_opt (fun x -> not (Map.mem subst x))
          |> function
          | Some varname ->
            let poly' = Map.remove poly (Var varname) in
            if Z.gt (coeff_of_var (Var varname) poly) Z.zero
            then Rel (Leq, poly', rhs)
            else Rel (Leq, Map.map poly' ~f:Z.neg, Z.neg rhs)
          | None -> t
          end
        | t -> t)
      branch
  in
  let branch = List.map (subst_ir subst) branch in
  let mod_phi = get_mod_phi_of_system branch in
  let possible_vals = first_n_numbers mod_phi in
  let rec loop env phi = function
    | [] -> return env
    | Var key :: tl when residue_guessable (Var key) phi ->
      let* data = possible_vals in
      let env = Map.set env ~key ~data in
      loop env phi tl
    | h :: tl -> loop env phi tl
  in
  let helper_filter = function
    | Rel (Div o, _, _) when Z.equal (Z.abs o) Z.one -> false
    | True -> false
    | t -> true
  in
  let* env = loop Map.empty branch elim_vars in
  let conj = branch |> List.map (subst_ir env) |> List.filter helper_filter in
  return { pivots; slacks = subst; residues = env; conj }
;;

let eliminate_linear_atoms_witnesses (conjs : t list) (elim_vars : atom list)
  : witness Seq.t
  =
  if is_gauss_system conjs
  then eliminate_flat_system_witnesses conjs elim_vars
  else Seq.return { pivots = []; slacks = Map.empty; residues = Map.empty; conj = conjs }
;;

let eliminate_linear_atoms_branches (conjs : t list) (elim_vars : atom list) =
  Seq.map (fun (w : witness) -> w.conj) (eliminate_linear_atoms_witnesses conjs elim_vars)
;;

let conjuncts_of = function
  | Land conjs -> Some conjs
  | True -> Some []
  | Rel (_, _, _) as rel -> Some [ rel ]
  | _ -> None
;;

let eliminate_existence_quantifier_branches (ir : t) =
  match ir with
  | Exists (elim_vars, body) ->
    (match conjuncts_of body with
     | Some conjs when is_gauss_system conjs ->
       eliminate_linear_atoms_branches conjs elim_vars
     | Some _ | None -> Seq.return [ ir ])
  | _ -> Seq.return [ ir ]
;;



let branches_to_formula branches =
  let rec loop acc branches =
    match branches () with
    | Seq.Nil -> lor_ acc
    | Seq.Cons (branch, branches) ->
      (match simpl (land_ branch) with
       | True -> True
       | Lnot True -> loop acc branches
       | branch -> loop (branch :: acc) branches)
  in
  loop [] branches
;;

let eliminate_existence_quantifier : t -> t =
  fun ir -> branches_to_formula (eliminate_existence_quantifier_branches ir)
;;

let branches_to_formula_with_witnesses (branches : witness Seq.t) : t * witness list =
  let rec loop acc ws branches =
    match branches () with
    | Seq.Nil -> lor_ acc, List.rev ws
    | Seq.Cons (w, branches) ->
      (match simpl (land_ w.conj) with
       | True -> True, [ w ]
       | Lnot True -> loop acc ws branches
       | branch -> loop (branch :: acc) ({ w with conj = [ branch ] } :: ws) branches)
  in
  loop [] [] branches
;;

let eliminate_linear_atoms (conjs : t list) (atoms : atom list) : t =
  branches_to_formula (eliminate_linear_atoms_branches conjs atoms)
;;

let eliminate_linear_atoms_with_witnesses (conjs : t list) (atoms : atom list)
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
        begin match conjuncts_of x with
        | Some conjs when is_gauss_system conjs ->
          let dnf = eliminate_existence_quantifier (Exists (elim_atoms, x)) in
          if keep_atoms = [] then dnf else exists keep_atoms dnf
        | None | Some _ -> exists atoms (aux x)
        end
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
      begin match linear_fv (land_ conjs) with
      (* | [] -> land_ (List.map aux conjs) *)
      | atoms when is_gauss_system conjs -> eliminate_linear_atoms conjs atoms
      | _ -> ir
      end
    | Rel (_, _, _) as r ->
      begin match linear_fv r with
      | [] -> r
      | atoms -> eliminate_linear_atoms [ r ] atoms
      end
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
    begin match elim_atoms, conjuncts_of x with
    | _ :: _, Some conjs when is_gauss_system conjs ->
      let ir, ws = eliminate_linear_atoms_with_witnesses conjs elim_atoms in
      (if keep_atoms = [] then ir else exists keep_atoms ir), ws
    | [], _ | _, None | _, Some _ -> simpl_quantifiers ir, []
    end
  | _ -> simpl_quantifiers ir, []
;;

let rec simpl_free_vars_with_witnesses (ir : t) : t * witness list =
  match simpl_quantifiers ir with
  | Lor xs ->
    let ys = List.map simpl_free_vars_with_witnesses xs in
    lor_ (List.map fst ys), List.concat_map snd ys
  | Land conjs as ir ->
    begin match linear_fv (land_ conjs) with
    | [] -> eliminate_free_vars ir, []
    | atoms when is_gauss_system conjs ->
      eliminate_linear_atoms_with_witnesses conjs atoms
    | _ -> ir, []
    end
  | Rel (_, _, _) as r ->
    begin match linear_fv r with
    | [] -> r, []
    | atoms -> eliminate_linear_atoms_with_witnesses [ r ] atoms
    end
  | ir -> eliminate_free_vars ir, []
;;

let%test_module "gaussqe (IR)" =
  (module struct
    let poly l = Map.of_alist_exn (List.map (fun (k, v) -> k, Z.of_int v) l)
    let show ir = Format.printf "%a@." pp (simpl ir)
    let show_raw ir = Format.printf "%a@." pp ir

    let%expect_test "coeff_of_var" =
      let ph = poly [ Var "x", 2; Var "y", 1 ] in
      List.iter
        (fun v -> Format.printf "%s@." (Z.to_string (coeff_of_var (Var v) ph)))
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
        [ Rel (Eq, poly [ Var "x", 2; Var "y", 1 ], Z.of_int 1)
        ; Rel (Eq, poly [ Var "x", 1; Var "y", 2; Var "z", 1 ], Z.of_int 3)
        ; Rel (Eq, poly [ Var "y", 1; Var "z", 2 ], Z.of_int 3)
        ]
      in
      List.iter
        (fun v -> Format.printf "%b@." (var_exists (Var v) ph))
        [ "y"; "x"; "z"; "q" ];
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
        [ Rel (Eq, poly [ Var "x", 2; Var "y", 1 ], Z.of_int 1)
        ; Rel (Eq, poly [ Var "x", 1; Var "y", 2; Var "z", 1 ], Z.of_int 3)
        ; Rel (Eq, poly [ Var "y", 1; Var "z", 2 ], Z.of_int 3)
        ]
      in
      List.iter
        (fun c ->
           match find_var_and_coeff (Var "y") c with
           | Some (coeff, tau, const) ->
             Format.printf
               "coeff=%s tau=%a const=%s@."
               (Z.to_string coeff)
               pp_polynom
               tau
               (Z.to_string const)
           | None -> Format.printf "None@.")
        ph;
      [%expect
        {|
        coeff=1 tau=((* 2 x) )
         const=1
        coeff=2 tau=((+ x z ) )
         const=3
        coeff=1 tau=((* 2 z) )
         const=3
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
        | Some ir -> show_raw ir
        | None -> Format.printf "None@."
      in
      (* 2 | (4z - 6) *)
      show_opt
        (divide_constraint_by_int
           (Z.of_int 2)
           (Rel (Div (Z.of_int 4), poly [ Var "z", 2 ], Z.of_int (-6))));
      (* (4x - 6 = 0) / 2 *)
      show_opt
        (divide_constraint_by_int
           (Z.of_int 2)
           (Rel (Eq, poly [ Var "x", 4 ], Z.of_int (-6))));
      (* (4x - 6 = 0) / 3 : not exact, so nothing is divided *)
      show_opt
        (divide_constraint_by_int
           (Z.of_int 3)
           (Rel (Eq, poly [ Var "x", 4 ], Z.of_int (-6))));
      [%expect
        {|
        (1z =(mod 2) -3)
        (2x = -3)
        None
        |}]
    ;;

    let%expect_test "bound_ok" =
      let atoms = [ Var "x0"; Var "x1" ] in
      let conj =
        land_
          [ Rel (Eq, poly [ Var "x0", -1; Var "x1", -1 ], Z.of_int (-22))
          ; Rel (Eq, poly [ Var "x0", -4; Var "x1", -3 ], Z.of_int (-76))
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
              [ Var "x0" ]
              (land_
                 [ Rel (Eq, poly [ Var "x0", -1 ], Z.of_int (-55))
                 ; Rel (Eq, poly [ Var "x0", 4; Var "x1", -1 ], Z.of_int 217)
                 ])));
      [%expect {| (1x1 = 3) |}]
    ;;

    let%expect_test "simpl_quantifiers: two vars, unique solution" =
      show
        (simpl_quantifiers
           (exists
              [ Var "x0"; Var "x1" ]
              (land_
                 [ Rel (Eq, poly [ Var "x0", -1; Var "x1", -1 ], Z.of_int (-22))
                 ; Rel (Eq, poly [ Var "x0", -4; Var "x1", -3 ], Z.of_int (-76))
                 ])));
      [%expect {| true |}]
    ;;

    let%expect_test "simpl_quantifiers: positive pivot" =
      show
        (simpl_quantifiers
           (exists
              [ Var "x0" ]
              (land_
                 [ Rel (Eq, poly [ Var "x0", 1 ], Z.of_int 6)
                 ; Rel (Eq, poly [ Var "x0", -4; Var "x1", 1 ], Z.of_int 29)
                 ])));
      [%expect {| (1x1 = 53) |}]
    ;;

    let%expect_test "simpl_quantifiers: free var on rhs" =
      show
        (simpl_quantifiers
           (exists
              [ Var "x0"; Var "x1" ]
              (land_
                 [ Rel (Eq, poly [ Var "x0", 2; Var "x1", 3 ], Z.of_int 1)
                 ; Rel (Eq, poly [ Var "x0", 5; Var "x1", 7; Var "z", -1 ], Z.zero)
                 ])));
      [%expect {| true |}]
    ;;

    let%expect_test "qelim eliminates purely-linear vars, keeps exponents" =
      let poly l = Map.of_alist_exn (List.map (fun (k, v) -> k, Z.of_int v) l) in
      let ir =
        exists
          [ Var "x3"; Var "x4" ]
          (land_
             [ Rel (Eq, poly [ Var "x3", 1; Pow2 "x1", 1 ], Z.of_int 5)
             ; Rel (Leq, poly [ Var "x4", 1; Pow2 "x2", 1 ], Z.of_int 10)
             ; Rel (Leq, poly [ Var "x3", 1; Var "x4", 1 ], Z.of_int 3)
             ])
      in
      Format.printf "%a@." pp (simpl_quantifiers ir);
      [%expect
        {| ((1pow2(x1) + 1pow2(x2) <= 12) | (-1pow2(x1) + -1pow2(x2) <= -12)) |}]
    ;;

    let%expect_test "a conjunction with a disjunct is not a gauss system" =
      let conjs =
        [ Rel (Eq, poly [ Var "x", 2; Var "y", -1 ], Z.of_int 3)
        ; lor_
            [ Rel (Eq, poly [ Var "x", 1 ], Z.of_int 0)
            ; Rel (Leq, poly [ Pow2 "z", 1 ], Z.of_int 1)
            ]
        ]
      in
      let ir, ws = eliminate_linear_atoms_with_witnesses conjs [ Var "x" ] in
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
      [%expect
        {|
        ((2x + -1y = 3) & ((1x = 0) | (1pow2(z) <= 1)))
        witnesses=1
        pivots=0 slacks=0 residues=0 conj=1
        |}]
    ;;

    let%expect_test "a non-system under a binder keeps the binder" =
      let ir =
        exists
          [ Var "x" ]
          (land_
             [ Rel (Eq, poly [ Var "x", 1; Var "y", 1 ], Z.of_int 2)
             ; lor_
                 [ Rel (Eq, poly [ Var "x", 1 ], Z.of_int 0)
                 ; Rel (Eq, poly [ Var "y", 1 ], Z.of_int 2)
                 ]
             ])
      in
      Format.printf "%a@." pp (simpl_quantifiers ir);
      [%expect {| (exists (x) ((1x + 1y = 2) & ((1x = 0) | (1y = 2)))) |}]
    ;;

    let%expect_test "eval_ground" =
      let subst = Map.of_alist_exn [ "x", Z.of_int 3; "y", Z.of_int (-1) ] in
      let decide ir =
        match eval_ground subst ir with
        | Some true -> "true"
        | Some false -> "false"
        | None -> "unknown"
      in
      let cases =
        (* A congruence is [poly = c (mod d)], so [poly - c] is what divides. *)
        [ Rel (Div (Z.of_int 2), poly [ Var "x", 1 ], Z.of_int 7)
        ; Rel (Div (Z.of_int 2), poly [ Var "x", 1 ], Z.of_int 6)
        ; Rel (Eq, poly [ Var "x", 1 ], Z.of_int 3)
        ; Rel (Neq, poly [ Var "x", 1 ], Z.of_int 3)
        ; Rel (Leq, poly [ Var "x", 1 ], Z.of_int 2)
          (* Degenerate atoms that [simpl] cannot decide on its own. *)
        ; Rel (Eq, Map.empty, Z.zero)
        ; Rel (Eq, Map.empty, Z.of_int 5)
        ; Rel (Div Z.zero, Map.empty, Z.zero)
        ; Rel (Div Z.zero, poly [ Var "x", 1 ], Z.of_int 3)
        ; Rel (Div Z.zero, poly [ Var "x", 1 ], Z.of_int 2)
          (* [Pow2 k] is [base ** k]; a negative exponent is left undecided. *)
        ; Rel (Eq, poly [ Pow2 "x", 1 ], Z.pow (Z.of_int !Config.base) 3)
        ; Rel (Eq, poly [ Pow2 "y", 1 ], Z.zero)
          (* Not ground: a variable the substitution does not bind. *)
        ; Rel (Eq, poly [ Var "z", 1 ], Z.zero)
          (* Connectives short-circuit on the value that is already decided. *)
        ; Land [ Rel (Eq, poly [ Var "x", 1 ], Z.of_int 3); Lnot True ]
        ; Lor [ Rel (Eq, poly [ Var "x", 1 ], Z.of_int 4); Unsupp "s" ]
        ; Lor
            [ Rel (Eq, poly [ Var "x", 1 ], Z.of_int 4)
            ; Rel (Eq, poly [ Var "z", 1 ], Z.of_int 4)
            ]
        ]
      in
      List.iteri (fun i ir -> Format.printf "case %d: %s@." (i + 1) (decide ir)) cases;
      [%expect
        {|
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
        case 14: false
        case 15: unknown
        case 16: unknown
        |}]
    ;;
  end)
;;
