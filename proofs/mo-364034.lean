import OMAStatements.S_mo_364034
import Mathlib

namespace OMA.P364034

lemma d2 (O v P : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (hv : ‖v‖ = 1) :
    dist P (O + t • v) ^ 2 =
      ‖P - O‖ ^ 2 - 2 * t * inner ℝ (P - O) v + t ^ 2 := by
  have h : P - (O + t • v) = (P - O) - t • v := by abel
  rw [dist_eq_norm, h, norm_sub_sq_real, inner_smul_right, norm_smul, hv]
  simp
  ring

end OMA.P364034

theorem OMA.solution : type_of% @OMA.S_mo_364034.main := by
  intro O v P a b c hv
  rw [OMA.P364034.d2 O v P a hv, OMA.P364034.d2 O v P b hv, OMA.P364034.d2 O v P c hv]
  ring
