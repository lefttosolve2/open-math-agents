import OMAStatements.S_mse_2258584
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2258584.main := by
  have alt : ∀ k : ℕ, ∑ i ∈ Finset.Icc 1 (2 * k), (-1 : ℝ) ^ (i + 1) / i = ∑ i ∈ Finset.Icc 1 (2 * k), (1 : ℝ) / i - ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / i := by
    intro k
    induction k with
    | zero => simp [Finset.Icc_eq_empty]
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
      simp only [Finset.sum_Icc_succ_top (show 1 ≤ 2 * k + 1 + 1 by omega), Finset.sum_Icc_succ_top (show 1 ≤ 2 * k + 1 by omega), Finset.sum_Icc_succ_top (show 1 ≤ k + 1 by omega)]
      rw [ih]
      have p1 : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by rw [pow_succ, pow_succ, pow_mul]; norm_num
      have p2 : (-1 : ℝ) ^ (2 * k + 1 + 1 + 1) = -1 := by rw [pow_succ, pow_succ, pow_succ, pow_mul]; norm_num
      rw [p1, p2]
      push_cast
      field_simp
      ring
  intro k
  rw [alt k]
  have h := Finset.sum_Ioc_consecutive (fun i : ℕ => (1 : ℝ) / i) (Nat.zero_le k) (show k ≤ 2 * k by omega)
  simp only [← Finset.Icc_add_one_left_eq_Ioc, zero_add] at h
  linarith
