Model recovery after `--free-elim` has to report the residues guessed in
lines 19-21, not only the pivot values: a variable that ends up with a
residue is not a pivot, so writing only the pivots leaves it at the default
`0` that `construct_model` assigns, and the printed model is wrong.

Here `x1` gets a residue (`3 x0 - x1 <= -4` becomes `x0 = (-4 - x1 + y)/3`
with `y` the slack and `x1 ≡ y (mod 3)`), so the model must mention it and
satisfy the input; `--check-model` re-evaluates the printed model against
the input. Regression for F2 of the T5 pre-check.

  $ cat > free-elim-model.smt2 <<-EOF
  > (set-logic LIA)
  > (declare-fun x0 () Int)
  > (declare-fun x1 () Int)
  > (assert (<= (+ (* 3 x0) (* (- 1) x1)) (- 4)))
  > (check-sat)
  > (get-model)
  > EOF

  $ Chro -bound -1 -no-over --free-elim --check-model free-elim-model.smt2
  sat (simpl)
  (
     (define-fun x0 () Int
      -1)
     (define-fun x1 () Int
      1)
  )
