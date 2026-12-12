import OMAStatements.S_mse_340862
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_340862.main := by
  intro n k hk _
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hf : ∀ j : ℕ, 2 ^ j ≤ (j + 1).factorial := by
    intro j
    induction j with
    | zero => simp
    | succ i ih =>
      rw [Nat.factorial_succ (i + 1), pow_succ]
      nlinarith [Nat.zero_le (i * (i + 1).factorial)]
  have hf' : ((2 : ℝ) ^ m) ≤ ((m + 1).factorial : ℝ) := by exact_mod_cast hf m
  have h1 := Nat.choose_le_pow_div (α := ℝ) (m + 1) n
  calc (n.choose (m + 1) : ℝ) ≤ (n : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) := h1
    _ ≤ (n : ℝ) ^ (m + 1) / 2 ^ m := div_le_div_of_nonneg_left (by positivity) (by positivity) hf'
