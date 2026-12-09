import OMAStatements.S_mse_3790698
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3790698.main := by
  have s1 : ∀ k : ℕ, ∑ n ∈ Finset.Icc 1 k, (n : ℝ) = k * (k + 1) / 2 := by
    intro k
    induction k with
    | zero =>
      rw [Finset.Icc_eq_empty (by norm_num)]
      simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      ring
  have s2 : ∀ k : ℕ, ∑ n ∈ Finset.Icc 1 k, (n : ℝ) ^ 2 = k * (k + 1) * (2 * k + 1) / 6 := by
    intro k
    induction k with
    | zero =>
      rw [Finset.Icc_eq_empty (by norm_num)]
      simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      ring
  intro k hk
  rw [s1, s2]
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  rw [div_eq_div_iff (div_pos (mul_pos (mul_pos hk' (by positivity)) (by positivity)) (by norm_num)).ne'
    (by positivity)]
  ring
