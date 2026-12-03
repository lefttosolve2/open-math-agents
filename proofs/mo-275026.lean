import OMAStatements.S_mo_275026

namespace OMA.P_mo_275026
open OMA.S_mo_275026

theorem solution : (∀ u : ℝ, 0 ≤ u → u ≤ 1 →
    (∫ z in u..(1:ℝ), z) + u*(1-u) ≤ 2/3) ∧
  ((∫ z in (1/3:ℝ)..(1:ℝ), z) + (1/3:ℝ)*(1-1/3) = 2/3) := by
  constructor
  · intro u _ _
    rw [integral_id]
    nlinarith [sq_nonneg (u - 1 / 3)]
  · rw [integral_id]
    norm_num

end OMA.P_mo_275026

theorem OMA.solution : type_of% @OMA.S_mo_275026.main := OMA.P_mo_275026.solution
