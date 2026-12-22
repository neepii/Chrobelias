(** GaussQE: Gaussian quantifier elimination over integer linear systems.

    ILEP Algorithm 1 (Chistikov, Mansutti, Starchak, ICALP 2024,
    arXiv:2407.07083), with the branch witnesses that let a caller recover the
    values of the eliminated variables from a model of the projected formula.

    The algorithm works over {!constr}: a linear constraint on {!param}s, where
    everything the algorithm does not eliminate is a parameter. T5 uses [Var]
    and [Pow2] only; T6 adds [Mod] for the remainders [(x mod k^y)]. [Ir] is
    consulted at the boundary only: {!constrs_of_ir} in, {!constrs_to_ir} out.

    This interface is generated with [cmitomli] from [lib__Ilep.cmi] and then
    annotated; the signatures are the compiler's, not retyped by hand. *)

(** The non-deterministic branch monad of Algorithm 1: a lazy sequence of
    branches, searched depth-first. *)
module NondeterministicMonad : sig
  val return : 'a -> 'a Seq.t
  val bind : 'a Seq.t -> ('a -> 'b Seq.t) -> 'b Seq.t
  val ( let* ) : 'a Seq.t -> ('a -> 'b Seq.t) -> 'b Seq.t
end

(** What the algorithm refuses to eliminate: a linear variable, [base ** x], or
    (T6) [x mod base ** y]. Coefficients live in the enclosing {!poly}. *)
type param =
  | Var of string
  | Pow2 of string
  | Mod of string * string

(** A linear combination of parameters with integer coefficients: the shape of
    the [tau] in a pivot [a * x + tau = c]. *)
type poly = (param, Z.t) Ir.Map.t

(** Values known for parameters. A parameter that is absent is unknown. *)
type values = (param, Z.t) Ir.Map.t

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

(** {2 The [Ir] boundary} *)

val param_of_atom : Ir.atom -> param

(** [None] for [Mod], which [Ir] cannot express. *)
val atom_of_param : param -> Ir.atom option

val poly_of_ir : Ir.polynom -> poly
val poly_to_ir : poly -> Ir.polynom option
val constr_of_ir : Ir.t -> constr option

(** The conjunction as constraints; [None] if a conjunct is not a [Rel] of
    [Var]/[Pow2] only, which is how non-linear-exponential input is refused. *)
val constrs_of_ir : Ir.t list -> constr list option

val constr_to_ir : constr -> Ir.t option
val constrs_to_ir : constr list -> Ir.t option

(** Slack and residue assignments, keyed by variable name, read as parameter
    values. *)
val values_of_subst : (string, Z.t) Ir.Map.t -> values

(** {2 Steps of Algorithm 1} *)

(** Line 11 and line 20: the positive least common multiple of the divisors of
    the divisibility constraints, [mod(φ)]. *)
val mod_phi : constr list -> Z.t

(** [0 .. n-1], the range a guess is drawn from. *)
val first_n : Z.t -> Z.t Seq.t

val coeff_of_var : string -> poly -> Z.t

(** Line 8: an equality [a * x + tau = 0] containing [x], as
    [(a, tau, c)]. *)
val find_var_and_coeff : string -> constr -> (Z.t * (param, Z.t) Ir.Map.t * Z.t) option

(** Line 6: whether a constraint of the system contains the variable. *)
val occurs_in : string -> constr list -> bool

(** Line 19: a variable of the system that only occurs in divisibility
    constraints, so a residue is enough to account for it. *)
val residue_var : string -> constr list -> bool

(** Line 10: the slack variables to be guessed, still unassigned. *)
val slack_vars_in_poly : (param, Z.t) Ir.Map.t -> string list

val map_constr : (Z.t -> Z.t) -> constr -> constr
val multiply_constr : Z.t -> constr -> constr

(** Line 14: divide by the previous lead coefficient [p]; [None] when the
    division is not exact, which aborts the branch as the paper's [assert]
    does. *)
val divide_constr : Z.t -> constr -> constr option

val divide_system : Z.t -> constr list -> constr list

(** Line 13: the vigorous substitution [φ[[-τ/a / x]]] of Section 3. *)
val vigorous_subst : string -> Z.t -> (param, Z.t) Ir.Map.t * Z.t -> constr -> constr

(** {2 Witnesses} *)

(** One elimination step: the pivot equality [a * x + tau = c] that removed
    [x], recorded before the vigorous substitution. [a] is non-zero. *)
type pivot =
  { var : string
  ; coeff : Z.t
  ; tau : poly
  ; rhs : Z.t
  }

(** What one non-deterministic branch of Algorithm 1 recorded: the pivots in
    elimination order, the slack guesses (lines 11-12), the residues (lines
    19-21), and the branch itself after lines 16-18, which is the disjunct a
    model is tested against. *)
type witness =
  { pivots : pivot list
  ; slacks : (string, Z.t) Ir.Map.t
  ; residues : (string, Z.t) Ir.Map.t
  ; conj : constr list
  }

(** Remark 8: which equalities the pivot of line 8 may be chosen from. *)
type origin =
  | Input_eq
  | Slack_eq
  | Derived

(** Line 14 over the origin-tagged system, which is how line 8 knows a pivot is
    an input equality. *)
val divide_tagged_system : Z.t -> (origin * constr) list -> (origin * constr) list

(** Lines 6-15 for one variable [x]: the system, the substitutions, the two lead
    coefficients and the pivot, over every choice Remark 8 allows. *)
val eliminate_one_var
  :  (origin * constr) list
  -> Ir.atom
  -> (string, Z.t) Ir.Map.t
  -> Z.t
  -> Z.t
  -> ((origin * constr) list * (string, Z.t) Ir.Map.t * Z.t * Z.t * pivot option) Seq.t

(** Line 18: apply the recorded substitutions. *)
val subst_constr : (string, Z.t) Ir.Map.t -> constr -> constr

(** [eval_poly] refuses to materialise [base ^ x] above this exponent. *)
val max_eval_exponent : int

(** [None] when a parameter of the term has no value. *)
val eval_poly : values -> poly -> Z.t option

(** [None] when the constraint cannot be decided; not to be read as false. *)
val eval_constr : values -> constr -> bool option

(** Whether a model satisfies a branch, used to pick the branch that the model
    of the DNF actually satisfies. *)
val eval_ground_system : values -> constr list -> bool option

(** {2 The algorithm} *)

(** No divisibility constraint: the systems Algorithm 1 assumes as input. *)
val is_linear_system : constr list -> bool

(** Lines 4-22 on a flat conjunction: one witness per non-deterministic branch,
    each branch already substituted. Lazy and depth-first, so a caller that
    accepts the first branch stops the search. *)
val gauss_qe : constr list -> Ir.atom list -> witness Seq.t

(** {!gauss_qe} when {!is_linear_system} holds, otherwise the single unchanged
    system as one branch. *)
val gauss_qe_on_linear : constr list -> Ir.atom list -> witness Seq.t

(** {!gauss_qe_on_linear} with the witnesses dropped. *)
val gauss_qe_branches : constr list -> Ir.atom list -> constr list Seq.t

val conjuncts_of : Ir.t -> Ir.t list option
val eliminate_existence_quantifier_branches : Ir.t -> constr list Seq.t option

(** [⋁_β ψ_β] of Theorem 3. *)
val dnf_of_branches : constr list Seq.t -> Ir.t

val eliminate_existence_quantifier : Ir.t -> Ir.t

(** The DNF and its witnesses, index [i] of the list being the [i]-th disjunct.
    Branches that simplify to false are dropped from both; a branch that
    simplifies to true makes the formula true and leaves that single witness. *)
val dnf_of_branches_with_witnesses : witness Seq.t -> Ir.t * witness list

val eliminate_linear_atoms : constr list -> Ir.atom list -> Ir.t

val eliminate_linear_atoms_with_witnesses
  :  constr list
  -> Ir.atom list
  -> Ir.t * witness list

(** The explicit existential quantifiers of the [Ir]: project the bound
    variables that occur only linearly, keep the ones that occur in exponents. *)
val simpl_quantifiers : Ir.t -> Ir.t

val linear_fv : Ir.t -> Ir.atom list

(** Free variables that occur only linearly, projected as if they were bound;
    satisfiability-preserving, and the caller must recover their values. *)
val eliminate_free_vars : Ir.t -> Ir.t

val simpl_free_vars : Ir.t -> Ir.t
val simpl_quantifiers_with_witnesses : Ir.t -> Ir.t * witness list

(** [--free-elim]: {!simpl_free_vars} with the witnesses of every elimination
    site, in the order the sites are visited. *)
val simpl_free_vars_with_witnesses : Ir.t -> Ir.t * witness list
