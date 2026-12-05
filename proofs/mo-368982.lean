import OMAStatements.S_mo_368982

/-!
# Coefficient characterization of divergence-free polynomial vector fields

We prove `OMA.S_mo_368982.main`: for `p, q, r : MvPolynomial (Fin 3) ℝ`,
`pderiv 0 p + pderiv 1 q + pderiv 2 r = 0` holds if and only if for every
monomial exponent `m : Fin 3 →₀ ℕ`, the shifted weighted coefficient sum vanishes.
-/

open MvPolynomial Finsupp

/-- Proof of `OMA.S_mo_368982.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_368982.main := by
  intro p q r
  rw [MvPolynomial.ext_iff]
  simp [MvPolynomial.coeff_pderiv]
