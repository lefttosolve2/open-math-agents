import OMAStatements.S_mse_1037765
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1037765.main := by
  intro a b c ha hb hc hne
  have key : 0 < (a - b) ^ 2 ∨ 0 < (b - c) ^ 2 := by
    by_cases h : a = b
    · right
      have hbc : b - c ≠ 0 := sub_ne_zero.mpr (fun h2 => hne ⟨h, h2⟩)
      exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hbc))
    · left
      exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr h)))
  rcases key with k | k <;> constructor <;>
    nlinarith [mul_nonneg (add_pos ha hb).le (sq_nonneg (a - b)), mul_nonneg (add_pos hb hc).le (sq_nonneg (b - c)),
      mul_nonneg (add_pos hc ha).le (sq_nonneg (c - a)), mul_nonneg ha.le (sq_nonneg (b - c)),
      mul_nonneg hb.le (sq_nonneg (c - a)), mul_nonneg hc.le (sq_nonneg (a - b)),
      mul_pos (add_pos ha hb) k, mul_pos (add_pos hb hc) k, mul_pos hc k, mul_pos ha k]
