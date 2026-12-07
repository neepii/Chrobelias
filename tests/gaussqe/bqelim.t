`-bqelim` bounds the number of branches quantifier elimination may explore
(task item 5: the guessed branches are searched depth-first and a branch
bound gives `unknown`).

  $ cat > bqelim.smt2 <<-EOF
  > (set-logic LIA)
  > (declare-fun x3 () Int)
  > (assert (exists ((x0 Int) (x1 Int) (x2 Int)) (and (<= (+ (* (- 3) x0) (* (- 2) x2)) 7) (<= (+ (* 3 x3) (* (- 2) x1)) 2) (<= (+ (* 3 x1) (* (- 2) x0) (* (- 1) x3)) (- 7)) (<= (+ (* 3 x1) (* (- 1) x0)) 4))))
  > (check-sat)
  > EOF

  $ Chro -bound -1 -no-over --qelim -bqelim 10 bqelim.smt2
  unknown (qelim bound)

The `--free-elim` path eliminates the free variable `x3` as well and must
honour the same bound:

  $ cat > bqelim.smt2 <<-EOF
  > (set-logic LIA)
  > (declare-fun x0 () Int)
  > (declare-fun x1 () Int)
  > (declare-fun x2 () Int)
  > (declare-fun x3 () Int)
  > (assert (<= (+ (* (- 3) x0) (* (- 2) x2)) 7))
  > (assert (<= (+ (* 3 x3) (* (- 2) x1)) 2))
  > (assert (<= (+ (* 3 x1) (* (- 2) x0) (* (- 1) x3)) (- 7)))
  > (assert (<= (+ (* 3 x1) (* (- 1) x0)) 4))
  > (check-sat)
  > EOF

  $ Chro -bound -1 -no-over --free-elim -bqelim 10 bqelim.smt2
  unknown (qelim bound)
