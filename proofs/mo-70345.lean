import OMAStatements.S_mo_70345
import Mathlib
open OMA.S_mo_70345 in
theorem OMA.solution : type_of% @OMA.S_mo_70345.main := by
  intro x n
  have hS : ∀ m : ℕ, S x m = (∑ i ∈ Finset.Icc 1 m, x i ^ 2) - (∑ i ∈ Finset.Icc 1 m, x i) ^ 2 / m := by
    intro m
    unfold S mean
    set T := ∑ i ∈ Finset.Icc 1 m, x i with hT
    have e : ∀ i ∈ Finset.Icc 1 m, (x i - T / m) ^ 2 = x i ^ 2 - 2 * (T / m) * x i + (T / m) ^ 2 :=
      fun i _ => by ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, ← hT]
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp
    · have hm : (m : ℝ) ≠ 0 := by positivity
      rw [show m + 1 - 1 = m by omega]
      field_simp
      ring
  rw [hS, hS]
  unfold mean
  rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
  set T := ∑ i ∈ Finset.Icc 1 n, x i
  set Q := ∑ i ∈ Finset.Icc 1 n, x i ^ 2
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    have hT0 : T = 0 := by simp [T]
    have hQ0 : Q = 0 := by simp [Q]
    rw [hT0, hQ0]; push_cast; ring
  · have hn : (n : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
