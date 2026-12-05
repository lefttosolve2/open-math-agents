import OMAStatements.S_mse_1758250
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1758250.main := by
  have hf : ∀ j : ℕ, 2 ^ (j + 1) ≤ Nat.factorial (j + 2) := by
    intro j
    induction j with
    | zero => decide
    | succ i ih =>
      rw [show i + 1 + 2 = (i + 2) + 1 by ring, Nat.factorial_succ, pow_succ]
      nlinarith
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_Icc_succ_top (by omega)]
    rw [show j + 1 - 1 = j by omega] at ih
    rw [show j + 1 + 1 - 1 = j + 1 by omega]
    have h1 : (1 : ℝ) / (Nat.factorial (j + 1 + 1) : ℝ) ≤ 1 / 2 ^ (j + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast hf j
    have e : (1 : ℝ) / 2 ^ (j + 1) = (1 / 2 ^ j) / 2 := by
      rw [pow_succ]
      field_simp
    linarith
