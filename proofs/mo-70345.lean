import OMAStatements.S_mo_70345
import Mathlib

open OMA.S_mo_70345

theorem OMA.P70345.S_eq (x : ℕ → ℝ) (n : ℕ) :
    S x n = (∑ i ∈ Finset.Icc 1 n, x i ^ 2) - (∑ i ∈ Finset.Icc 1 n, x i) ^ 2 / n := by
  unfold S mean
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    field_simp
    ring

theorem OMA.solution : type_of% @OMA.S_mo_70345.main := by
  intro x n
  rw [OMA.P70345.S_eq, OMA.P70345.S_eq, mean, Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega)]
  push_cast
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
