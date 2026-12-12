import OMAStatements.S_mse_2094253
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2094253.main := by
  intro n x h
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      simp at h
    · exact h0
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have cs : (∑ i, x i) ^ 2 ≤ (Finset.univ.card : ℝ) * ∑ i, x i ^ 2 := sq_sum_le_card_mul_sum_sq
  rw [h, Finset.card_univ, Fintype.card_fin] at cs
  rw [div_le_iff₀ hnr]
  linarith
