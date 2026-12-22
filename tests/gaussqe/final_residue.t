Final residues (lines 19-21).

After all pivots, a bound variable that still occurs only inside a divisibility
gets a residue guessed in `0 .. mod(φ) - 1` and substituted. The residue shows
up directly as the constant side of the surviving divisibility.

Here `z` is the last variable: the pivot on `y` leaves `z - w = 0 (mod 2)`, and
`z` then occurs only there. Pinning `z` to 0 picks the residue 0:

  $ cat > res0.smt2 <<-EOF
  > (set-logic QF_LIA)
  > (declare-fun w () Int)
  > (assert (exists ((y Int) (z Int))
  >   (and (= (+ (* 2 y) z) w) (<= 0 z) (<= z 0))))
  > (check-sat)
  > EOF

  $ Chro -bound -1 --qelim --dsimpl res0.smt2
  (assert (=(mod 2) (* (- 1) w)  0)
  )
  sat (nfa)
g
Pinning `z` to 1 picks the residue 1, which is the second value of the guess
range `0 .. 2 - 1`:

  $ cat > res1.smt2 <<-EOF
  > (set-logic QF_LIA)
  > (declare-fun w () Int)
  > (assert (exists ((y Int) (z Int))
  >   (and (= (+ (* 2 y) z) w) (<= 1 z) (<= z 1))))
  > (check-sat)
  > EOF

  $ Chro -bound -1 --qelim --dsimpl res1.smt2
  (assert (=(mod 2) (* (- 1) w)  -1)
  )
  sat (nfa)

The residue decides the answer: with `z = 1` the constraint is `w = 1 (mod 2)`,
so an even `w` is unsatisfiable.

  $ cat > res1-unsat.smt2 <<-EOF
  > (set-logic QF_LIA)
  > (declare-fun w () Int)
  > (assert (exists ((y Int) (z Int))
  >   (and (= (+ (* 2 y) z) w) (<= 1 z) (<= z 1))))
  > (assert (= w 2))
  > (check-sat)
  > EOF

  $ Chro -bound -1 --qelim res1-unsat.smt2
  unsat (over)
