import OMAStatements.S_mo_458817
import Mathlib

/-! The integrand does not depend on `x` and `(0, 1)` has measure `1`, so `F t = 1` for `t = 0` and
`F t = 0` otherwise. Continuity at `0` would give `|F (δ / 2) - F 0| < 1 / 2` for some `δ > 0`, but
this quantity is `1`. -/

theorem OMA.solution : type_of% @OMA.S_mo_458817.main := by
  intro F
  have hF : ∀ t : ℝ, F t = if t = 0 then 1 else 0 := by
    intro t
    show (∫ _ in Set.Ioo (0 : ℝ) 1, (if t = 0 then (1 : ℝ) else 0)) = _
    rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one, sub_zero, one_smul]
  refine ⟨by rw [hF]; exact if_pos rfl, ?_⟩
  intro hc
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hc (1 / 2) (by norm_num)
  have h1 := h (x := δ / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ)
  rw [hF, hF, if_neg (half_pos hδ).ne', if_pos rfl, Real.dist_eq] at h1
  norm_num at h1
