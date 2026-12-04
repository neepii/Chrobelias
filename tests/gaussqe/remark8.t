Remark 8: the pivot is an input equality, so the elimination does not branch.

A free variable [w] stays in the projected formula, so the result is not
trivially true and the branch structure is visible: --qelim leaves a single
conjunction (one branch) rather than a disjunction of branches.

  $ cat > remark8.smt2 <<-EOF
  > (set-logic QF_LIA)
  > (declare-fun w () Int)
  > (assert (exists ((x0 Int) (x1 Int))
  >   (and
  >     (= x0 0) (= x1 1)
  >     (<= 0 x0) (<= 0 x1)
  >     (<= x0 w) (<= x1 w)
  >     (<= x0 (+ w 1)) (<= x1 (+ w 1))
  >   )))
  > (check-sat)
  > EOF

Each bound variable is pinned by one input equality and also bounded by three
inequalities. Without Remark 8 the pivot could be any of the four equalities
containing the variable (one input plus three slack), so the two eliminations
would branch 4^2 = 16 ways. With Remark 8 the pivot is the input equality, so
the projected formula is a single conjunction:

  $ Chro -bound -1 --qelim --dsimpl remark8.smt2
  (assert (<= (* (- 1) w)  -1) )
  (assert (<= (* (- 1) w)  0) )
  
  sat (nfa)

Without --qelim the binder is left in place:

  $ Chro -bound -1 remark8.smt2
  sat (nfa)
