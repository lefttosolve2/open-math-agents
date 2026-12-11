import OMAStatements.S_mse_2694178
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2694178.main := by
  intro n x y h
  have key : ∀ t : ℝ, 0 ≤ 2 * t * inner ℝ x y + t ^ 2 * ‖y‖ ^ 2 := by
    intro t
    have h2 := norm_add_sq_real x (t • y)
    rw [real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h2
    have h3 : ‖x‖ ^ 2 ≤ ‖x + t • y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h t) 2
    linarith
  obtain ⟨s, hs⟩ : ∃ s, s = inner ℝ x y := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ‖y‖ ^ 2 := ⟨_, rfl⟩
  rw [← hs]
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have k := key (-s / (q + 1))
  rw [← hs, ← hq] at k
  have e : 2 * (-s / (q + 1)) * s + (-s / (q + 1)) ^ 2 * q = -(s ^ 2 * (q + 2)) / (q + 1) ^ 2 := by
    field_simp
    ring
  rw [e, le_div_iff₀ (by positivity)] at k
  have hs2 : s ^ 2 = 0 := by nlinarith [sq_nonneg s]
  exact pow_eq_zero_iff two_ne_zero |>.mp hs2
