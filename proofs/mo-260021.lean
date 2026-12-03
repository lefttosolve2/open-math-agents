import OMAStatements.S_mo_260021

namespace OMA.P_mo_260021
open OMA.S_mo_260021

theorem solution : ∀ (g a r : ℝ), 0 < g →
    (∫ x in -r..r, Real.exp (-g*x^2 + 2*a*x)) =
      Real.exp (a^2/g) * (∫ x in -r..r, Real.exp (-g*(x-a/g)^2)) := by
  intro g a r hg
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [← Real.exp_add]
  congr 1
  have hg0 : g ≠ 0 := ne_of_gt hg
  field_simp [hg0]
  ring

end OMA.P_mo_260021

theorem OMA.solution : type_of% @OMA.S_mo_260021.main := OMA.P_mo_260021.solution
