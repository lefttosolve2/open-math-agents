import OMAStatements.S_mo_70345
import Mathlib

open OMA.S_mo_70345 in
lemma OMA.S_eq (x : ℕ → ℝ) (n : ℕ) : S x n = ∑ i ∈ Finset.Icc 1 n, x i ^ 2 - (∑ i ∈ Finset.Icc 1 n, x i) ^ 2 / n := by
  unfold S mean
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_const, Nat.card_Icc]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : (n:ℝ) ≠ 0 := by positivity
    simp only [nsmul_eq_mul, Nat.add_sub_cancel]
    field_simp; ring

open OMA.S_mo_70345 in
theorem OMA.solution : type_of% @OMA.S_mo_70345.main := by
  intro x n
  rw [OMA.S_eq, OMA.S_eq, mean, Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
  push_cast
  set A := ∑ i ∈ Finset.Icc 1 n, x i
  set B := ∑ i ∈ Finset.Icc 1 n, x i ^ 2
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [A, B]
  · have : (n:ℝ) ≠ 0 := by positivity
    field_simp; ring
