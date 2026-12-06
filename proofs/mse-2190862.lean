import OMAStatements.S_mse_2190862
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2190862.main := by
  intro X Y _ _ _ _ T b hb h x y hxy
  have h1 := h (x - y)
  rw [map_sub, hxy, sub_self, norm_zero] at h1
  have h2 : ‖x - y‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (x - y)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp h2)
