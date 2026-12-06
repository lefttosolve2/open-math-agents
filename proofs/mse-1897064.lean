import OMAStatements.S_mse_1897064
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1897064.main := by
  intro A B C hA hB hC hs h
  have hpi := Real.pi_pos
  have hC' : C = Real.pi - (A + B) := by linarith
  have hcC : Real.cos C = -(Real.cos A * Real.cos B - Real.sin A * Real.sin B) := by
    rw [hC', Real.cos_pi_sub, Real.cos_add]
  have key : Real.cos A * Real.cos B * Real.cos C = 0 := by
    have sA := Real.sin_sq_add_cos_sq A
    have sB := Real.sin_sq_add_cos_sq B
    rw [hcC] at h ⊢
    linear_combination (-1 / 2 : ℝ) * h + (1 / 2 : ℝ) * Real.sin B ^ 2 * sA + (1 / 2 : ℝ) * (1 - Real.cos A ^ 2) * sB
  have conv : ∀ x : ℝ, 0 < x → x < Real.pi → Real.cos x = 0 → x = Real.pi / 2 := by
    intro x h0 h1 hx
    exact Real.injOn_cos ⟨h0.le, h1.le⟩ ⟨by linarith, by linarith⟩ (by rw [hx, Real.cos_pi_div_two])
  rcases mul_eq_zero.mp key with hab | hc0
  · rcases mul_eq_zero.mp hab with ha | hb
    · exact Or.inl (conv A hA (by linarith) ha)
    · exact Or.inr (Or.inl (conv B hB (by linarith) hb))
  · exact Or.inr (Or.inr (conv C hC (by linarith) hc0))
