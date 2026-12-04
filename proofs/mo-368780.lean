import OMAStatements.S_mo_368780

namespace OMA.P_mo_368780

open OMA.S_mo_368780

theorem solution :
    (0 : ℝ)^2 ≤ 1 ∧
    ((1 * 0 * 0 * 1 + 1)⁻¹ * 1 * 0 : ℝ) = 0 ∧
    (1 * (0 : ℝ) * 0 * 1) = 0 ∧
    (1 : ℝ)^2 ≤ 1 ∧
    (1 - 1 * 1 * (1/2 : ℝ))^2 + (1/2 : ℝ)^2 <
      (1 - 0 * 1 * 0 : ℝ)^2 + 0^2 := by
  norm_num

end OMA.P_mo_368780

theorem OMA.solution : type_of% @OMA.S_mo_368780.main := OMA.P_mo_368780.solution
