import OMAStatements.S_mse_424150
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_424150.main := by
  intro a b c ha hb hc
  have k : ∀ u v : ℝ, 0 < u → 0 < v → (u + v) / 2 ≤ (u ^ 2 + v ^ 2) / (u + v) := by
    intro u v hu hv
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith [sq_nonneg (u - v)]
  linarith [k b c hb hc, k c a hc ha, k a b ha hb]
