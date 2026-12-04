Lines 16-18: an equality left with an unassigned slack becomes a non-strict
inequality.

A positive pivot coefficient keeps the equality as-is:

  $ cat > pos.smt2 <<-EOF
  > (set-logic QF_LIA)
  > (declare-fun y () Int)
  > (assert (exists ((x Int)) (and (= (+ x y) 3) (<= y 5))))
  > (check-sat)
  > EOF

  $ Chro -bound -1 --qelim --dsimpl pos.smt2
  (assert (<= y  5)
  )
  sat (nfa)

A negative pivot coefficient (`x` has coefficient -1) flips the sign of the
slack; the code negates the whole equality before emitting the inequality, and
the projected constraint is the same `y <= 5`:

  $ cat > neg.smt2 <<-EOF
  > (set-logic QF_LIA)
  > (declare-fun y () Int)
  > (assert (exists ((x Int)) (and (= (- y x) 3) (<= y 5))))
  > (check-sat)
  > EOF

  $ Chro -bound -1 --qelim --dsimpl neg.smt2
  (assert (<= y  5)
  )
  sat (nfa)

The inequality is not a mere presentation choice: pinning the free variable
above the bound makes the system unsatisfiable.

  $ cat > pos-unsat.smt2 <<-EOF
  > (set-logic QF_LIA)
  > (declare-fun y () Int)
  > (assert (exists ((x Int)) (and (= (+ x y) 3) (<= y 5))))
  > (assert (= y 7))
  > (check-sat)
  > EOF

  $ Chro -bound -1 --qelim pos-unsat.smt2
  unsat (over)
