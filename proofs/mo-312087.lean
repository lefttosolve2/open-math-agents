import OMAStatements.S_mo_312087

namespace OMA.P_mo_312087

open OMA.S_mo_312087

theorem solution : ∀ (c w : ℂ) (R : ℝ), w ∈ Metric.ball c R →
    (∮ z in C(c, R), (z - w)⁻¹) = 2 * Real.pi * Complex.I := by
  intro c w R hw
  exact circleIntegral.integral_sub_inv_of_mem_ball hw

end OMA.P_mo_312087

theorem OMA.solution : type_of% @OMA.S_mo_312087.main := OMA.P_mo_312087.solution
