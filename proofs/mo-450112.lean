import OMAStatements.S_mo_450112

namespace OMA.P_mo_450112
open OMA.S_mo_450112 Polynomial

theorem solution : (X : ℚ[X])^13 ∣ approximation^5 + approximation + X := by
  refine ⟨(-35 : ℚ[X]) + (110 : ℚ[X]) * X ^ 4 + (-405 : ℚ[X]) * X ^ 8 + (851 : ℚ[X]) * X ^ 12 + (-2025 : ℚ[X]) * X ^ 16 + (2750 : ℚ[X]) * X ^ 20 + (-4375 : ℚ[X]) * X ^ 24 + (3125 : ℚ[X]) * X ^ 28 + (-3125 : ℚ[X]) * X ^ 32, ?_⟩
  dsimp only [approximation]
  ring

end OMA.P_mo_450112

theorem OMA.solution : type_of% @OMA.S_mo_450112.main := OMA.P_mo_450112.solution
