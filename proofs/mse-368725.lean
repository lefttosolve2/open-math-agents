import OMAStatements.S_mse_368725
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_368725.main := by
  intro a b hb hab n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at ih ⊢
    push_cast at ih ⊢
    have hbn : b ^ (k + 1) ≤ a ^ (k + 1) := pow_le_pow_left₀ hb.le hab.le _
    have e1 := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ a)
    have e2 := mul_le_mul_of_nonneg_right hbn (by linarith : (0 : ℝ) ≤ a - b)
    have e3 : a * (((k : ℝ) + 1) * a ^ k * (a - b)) = ((k : ℝ) + 1) * a ^ (k + 1) * (a - b) := by ring
    have e4 : a ^ (k + 1 + 1) - b ^ (k + 1 + 1) = a * (a ^ (k + 1) - b ^ (k + 1)) + b ^ (k + 1) * (a - b) := by ring
    rw [e4]
    nlinarith [e1, e2, e3]
