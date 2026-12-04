import OMAStatements.S_mse_4535197
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4535197.main := by
  intro x
  have e : ∀ t : ℝ, t ^ 10 - t ^ 8 + 8 * t ^ 6 - 24 * t ^ 4 + 32 * t ^ 2 - 48 = (t ^ 2 - 2) * (t ^ 8 + t ^ 6 + 10 * t ^ 4 - 4 * t ^ 2 + 24) := fun t => by ring
  have hq : 0 < x ^ 8 + x ^ 6 + 10 * x ^ 4 - 4 * x ^ 2 + 24 := by
    nlinarith [pow_two_nonneg (x ^ 4), pow_two_nonneg (x ^ 3), sq_nonneg (x ^ 2 - 1 / 5)]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · intro h
    rw [e] at h
    have hx2 : x ^ 2 = Real.sqrt 2 ^ 2 := by
      rw [h2]
      rcases mul_eq_zero.mp h with h | h
      · linarith
      · linarith
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hx2
  · rintro (rfl | rfl)
    · rw [e]
      simp [h2]
    · rw [e]
      simp [neg_sq, h2]
