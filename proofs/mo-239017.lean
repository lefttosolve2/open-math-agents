import OMAStatements.S_mo_239017

/-!
# Squared-derivative identity for the proposed trefoil Weierstrass data (Proof)

We prove `OMA.S_mo_239017.main`. Differentiating the three complex polynomials termwise
yields `(1 - 4z)^2 + (-i(1 + 4z))^2 + (-6i z^2)^2 = -16z - 36z^4`, which equals `-52 != 0` at `z = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239017.main := by
  intro z
  have hd1 : HasDerivAt (fun w : ℂ => w - 2 * w ^ 2)
      (1 - 2 * (((2 : ℕ) : ℂ) * z ^ (2 - 1))) z :=
    (hasDerivAt_id z).sub ((hasDerivAt_pow 2 z).const_mul 2)
  have hd2 : HasDerivAt (fun w : ℂ => -Complex.I * (w + 2 * w ^ 2))
      (-Complex.I * (1 + 2 * (((2 : ℕ) : ℂ) * z ^ (2 - 1)))) z :=
    ((hasDerivAt_id z).add ((hasDerivAt_pow 2 z).const_mul 2)).const_mul (-Complex.I)
  have hd3 : HasDerivAt (fun w : ℂ => -2 * Complex.I * w ^ 3)
      (-2 * Complex.I * (((3 : ℕ) : ℂ) * z ^ (3 - 1))) z :=
    (hasDerivAt_pow 3 z).const_mul (-2 * Complex.I)
  constructor
  · rw [hd1.deriv, hd2.deriv, hd3.deriv]
    norm_num
    ring_nf
    rw [Complex.I_sq]
    ring
  · intro h
    have hre := congr_arg Complex.re h
    norm_num at hre
