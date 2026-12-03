import OMAStatements.S_mo_368982

namespace OMA.P_mo_368982

open OMA.S_mo_368982 MvPolynomial Finsupp

theorem solution : ∀ p q r : MvPolynomial (Fin 3) ℝ,
  pderiv 0 p + pderiv 1 q + pderiv 2 r = 0 ↔
  ∀ m : Fin 3 →₀ ℕ,
    coeff (m + single 0 1) p * (m 0 + 1) +
    coeff (m + single 1 1) q * (m 1 + 1) +
    coeff (m + single 2 1) r * (m 2 + 1) = 0 := by
  intro p q r
  rw [MvPolynomial.ext_iff]
  refine forall_congr' fun m => ?_
  simp only [coeff_add, coeff_zero, coeff_pderiv, Nat.cast_add, Nat.cast_one]

end OMA.P_mo_368982

theorem OMA.solution : type_of% @OMA.S_mo_368982.main := OMA.P_mo_368982.solution
