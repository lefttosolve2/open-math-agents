import OMAStatements.S_mse_307037
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_307037.main := by
  have alt : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 (2 * n), (-1 : ℚ) ^ (k + 1) / k =
      ∑ k ∈ Finset.Icc 1 (2 * n), (1 : ℚ) / k - ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / k := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
      rw [Finset.sum_Icc_succ_top (by omega)]
      rw [Finset.sum_Icc_succ_top (by omega)]
      rw [Finset.sum_Icc_succ_top (by omega)]
      rw [Finset.sum_Icc_succ_top (by omega)]
      rw [Finset.sum_Icc_succ_top (by omega)]
      rw [ih]
      have p1 : (-1 : ℚ) ^ (2 * m + 1 + 1) = 1 := by
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]
        norm_num
      have p2 : (-1 : ℚ) ^ (2 * m + 1 + 1 + 1) = -1 := by
        rw [show 2 * m + 1 + 1 + 1 = 2 * (m + 1) + 1 by ring, pow_succ, pow_mul]
        norm_num
      rw [p1, p2]
      push_cast
      have e : (1 : ℚ) / (2 * (m : ℚ) + 1 + 1) - 1 / ((m : ℚ) + 1) / 2 = 0 := by
        rw [div_div, show ((m : ℚ) + 1) * 2 = 2 * (m : ℚ) + 1 + 1 by ring, sub_self]
      linear_combination (-2 : ℚ) * e
  intro n
  rw [alt n]
  have split : ∑ k ∈ Finset.Icc 1 (2 * n), (1 : ℚ) / k =
      ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / k + ∑ k ∈ Finset.Icc (n + 1) (2 * n), (1 : ℚ) / k := by
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_consecutive _ (by omega) (by omega)]
  have shift : ∑ k ∈ Finset.Icc (n + 1) (2 * n), (1 : ℚ) / k = ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k + n) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      Finset.sum_Ico_eq_sum_range, show 2 * n + 1 - (n + 1) = n by omega, show n + 1 - 1 = n by omega]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    congr 1
    ring
  rw [split, shift]
  ring
