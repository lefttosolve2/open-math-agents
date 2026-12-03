import OMAStatements.S_mo_421014

namespace OMA.P_mo_421014

open OMA.S_mo_421014

theorem solution : ∀ n : ℕ, (1/2 : ℂ) * riemannZeta (-2*((n:ℂ)+1)) = 0 := by
  intro n
  rw [riemannZeta_neg_two_mul_nat_add_one n, mul_zero]

end OMA.P_mo_421014

theorem OMA.solution : type_of% @OMA.S_mo_421014.main := OMA.P_mo_421014.solution
