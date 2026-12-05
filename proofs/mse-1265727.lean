import OMAStatements.S_mse_1265727
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1265727.main := by
  intro a h
  have inv : ∀ n : ℕ, a n ≤ a 0 + 2 - 2 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [h k]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have key : 1 / ((k : ℝ) + 1) ^ 2 ≤ 2 / ((k : ℝ) + 1) - 2 / ((k : ℝ) + 1 + 1) := by
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg hk hk, mul_nonneg (mul_nonneg hk hk) hk]
      push_cast
      linarith
  refine ⟨a 0 + 2, fun n => ?_⟩
  have h1 := inv n
  have h2 : 0 < 2 / ((n : ℝ) + 1) := by positivity
  linarith
