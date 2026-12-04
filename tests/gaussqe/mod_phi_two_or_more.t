Divisibilities with mod(φ) > 1.

mod(φ) is the lcm of the divisors GaussQE has produced so far. A pivot with
coefficient |a| contributes a divisibility of modulus |a| (line 14), so the
modulus seen by the next step is at least |a|.

One pivot of coefficient 2 turns `2x = w` into `w = 0 (mod 2)`:

  $ cat > mod2.smt2 <<-EOF
  > (set-logic QF_LIA)
  > (declare-fun w () Int)
  > (assert (exists ((x Int))
  >   (and (= (* 2 x) w)
  >        (<= 0 x)
  >        (<= x 5))))
  > (check-sat)
  > EOF

  $ Chro -bound -1 --qelim --dsimpl mod2.smt2
  (assert (=(mod 2) (* (- 1) w)  0) )
  (assert (<= (* (- 1) w)  0) )
  (assert (<= w  10) )
  
  sat (nfa)

So `w` is even and `0 <= w <= 10`, which is exactly `2x = w` with `0 <= x <= 5`.

Two pivots of coefficients 2 and 3 push mod(φ) to lcm(2, 3) = 6:

  $ cat > mod6.smt2 <<-EOF
  > (set-logic QF_LIA)
  > (declare-fun w () Int)
  > (assert (exists ((x Int) (y Int))
  >   (and (= (* 2 x) w)
  >        (= (* 3 y) (+ w 1))
  >        (<= 0 w))))
  > (check-sat)
  > EOF

  $ Chro -bound -1 --qelim --dsimpl mod6.smt2
  (assert (=(mod 6) (* (- 2) w)  2) )
  (assert (=(mod 6) (* (- 3) w)  0) )
  (assert (<= (* (- 6) w)  0) )
  
  sat (nfa)

Both divisibilities are stated over the lcm modulus 6. Together they say `w`
is even (`3w = 0 (mod 6)`) and `w = 2 (mod 3)`, i.e. `w = 2 (mod 6)`, with
`w >= 0`.
