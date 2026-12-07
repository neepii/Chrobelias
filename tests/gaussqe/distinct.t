`distinct` (`≠`) is not part of Algorithm 1: the paper eliminates `x` from
systems of `=` and `≤` only, because it substitutes `x` by `-τ/a` and needs
the variable to occur in no relation that is not rewritten. A variable that
occurs in a `≠` constraint must therefore be left in place.

Eliminating it anyway answers `unsat` for these two satisfiable systems
(`y = 2^30`, `x = y + 1`). Regression for F1 of the T5 pre-check.

  $ cat > distinct-free.smt2 <<-EOF
  > (set-logic ALL)
  > (declare-fun x () Int)
  > (declare-fun y () Int)
  > (declare-fun z () Int)
  > (declare-fun w () Int)
  > (assert (and (= y (exp 2 w)) (= z (+ y 2)) (<= 30 w) (<= y x) (<= x z) (distinct x y) (distinct x z)))
  > (check-sat)
  > EOF

  $ Chro -bound -1 -no-over --free-elim distinct-free.smt2
  sat (nfa)

The same system with `x` bound by an explicit `∃`:

  $ cat > distinct-qelim.smt2 <<-EOF
  > (set-logic ALL)
  > (declare-fun y () Int)
  > (declare-fun z () Int)
  > (declare-fun w () Int)
  > (assert (and (= y (exp 2 w)) (= z (+ y 2)) (<= 30 w) (exists ((x Int)) (and (<= y x) (<= x z) (distinct x y) (distinct x z)))))
  > (check-sat)
  > EOF

  $ Chro -bound -1 -no-over --qelim distinct-qelim.smt2
  sat (nfa)
