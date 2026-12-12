import OMAStatements.S_mse_1989347
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1989347.main := by
  intro x y z hx hy hz
  have fac : ∀ t : ℝ, 6 * t ^ 4 - 7 * t + 1 = 0 → t = 1 ∨ 6 * t ^ 3 + 6 * t ^ 2 + 6 * t - 1 = 0 := by
    intro t h
    have e : (t - 1) * (6 * t ^ 3 + 6 * t ^ 2 + 6 * t - 1) = 6 * t ^ 4 - 7 * t + 1 := by ring
    have h0 : (t - 1) * (6 * t ^ 3 + 6 * t ^ 2 + 6 * t - 1) = 0 := by rw [e]; exact h
    rcases mul_eq_zero.1 h0 with h1 | h1
    · left; linarith
    · right; exact h1
  have inj : ∀ s t : ℝ, 6 * s ^ 3 + 6 * s ^ 2 + 6 * s - 1 = 0 → 6 * t ^ 3 + 6 * t ^ 2 + 6 * t - 1 = 0 → s = t := by
    intro s t hs ht
    have e : (s - t) * (6 * (s ^ 2 + s * t + t ^ 2 + s + t + 1)) = 0 := by linear_combination hs - ht
    have hpos : 0 < 6 * (s ^ 2 + s * t + t ^ 2 + s + t + 1) := by
      nlinarith [sq_nonneg (s + (t + 1) / 2), sq_nonneg (t + 1 / 3)]
    rcases mul_eq_zero.1 e with h1 | h1
    · linarith
    · linarith
  rcases fac x hx with h1 | h1 <;> rcases fac y hy with h2 | h2 <;> rcases fac z hz with h3 | h3 <;>
    first
      | (left; linarith)
      | (right; left; linarith)
      | (right; right; linarith)
      | (left; exact inj _ _ h1 h2)
      | (right; left; exact inj _ _ h2 h3)
      | (right; right; exact inj _ _ h1 h3)
