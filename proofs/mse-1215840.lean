import OMAStatements.S_mse_1215840
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1215840.main := by
  have aux : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 (2 * n), (-1 : ℤ) ^ k * (k : ℤ) ^ 2 = (2 * (n : ℤ) + 1) * n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_Icc_succ_top (show 1 ≤ 2 * m + 1 + 1 by omega),
        Finset.sum_Icc_succ_top (show 1 ≤ 2 * m + 1 by omega), ih]
      have e1 : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
        rw [pow_succ, pow_mul]
        norm_num
      have e2 : (-1 : ℤ) ^ (2 * m + 1 + 1) = 1 := by
        rw [pow_succ, pow_succ, pow_mul]
        norm_num
      rw [e1, e2]
      push_cast
      ring
  intro n _
  exact aux n
