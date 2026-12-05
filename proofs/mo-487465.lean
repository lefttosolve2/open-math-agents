import OMAStatements.S_mo_487465
import Mathlib

open OMA.S_mo_487465 Polynomial

theorem OMA.alt487465 (d : ℕ) (hodd : Odd d) :
    ∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i * (d.choose i : ℤ) ^ 2 = 0 := by
  have hrefl := Finset.sum_range_reflect (fun i => (-1 : ℤ) ^ i * (d.choose i : ℤ) ^ 2) (d + 1)
  have hneg : ∀ j ∈ Finset.range (d + 1),
      (-1 : ℤ) ^ (d + 1 - 1 - j) * ((d.choose (d + 1 - 1 - j) : ℕ) : ℤ) ^ 2
        = -((-1 : ℤ) ^ j * (d.choose j : ℤ) ^ 2) := by
    intro j hj
    have hj' : j ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have e : d + 1 - 1 - j = d - j := by omega
    rw [e, Nat.choose_symm hj']
    have h1 : (-1 : ℤ) ^ (d - j) * (-1) ^ j = -1 := by
      rw [← pow_add, Nat.sub_add_cancel hj', hodd.neg_one_pow]
    have h2 : ((-1 : ℤ) ^ j) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      simp
    linear_combination ((-1 : ℤ) ^ j * (d.choose j : ℤ) ^ 2) * h1
      - ((-1 : ℤ) ^ (d - j) * (d.choose j : ℤ) ^ 2) * h2
  rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib] at hrefl
  linarith

theorem OMA.sq487465 {R : Type} [CommRing R] (y : R) (d : ℕ) (hodd : Odd d) :
    ∑ i ∈ Finset.range (d + 1), ((d.choose i : ℕ) : R) ^ 2 * y ^ (d - i) * (-y) ^ i = 0 := by
  have h : ∀ i ∈ Finset.range (d + 1), ((d.choose i : ℕ) : R) ^ 2 * y ^ (d - i) * (-y) ^ i
      = y ^ d * (((-1 : ℤ) ^ i * (d.choose i : ℤ) ^ 2 : ℤ) : R) := by
    intro i hi
    have hi' : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have e : y ^ d = y ^ (d - i) * y ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
    rw [e, neg_pow]
    push_cast
    ring
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, ← Int.cast_sum, OMA.alt487465 d hodd,
    Int.cast_zero, mul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_487465.main := by
  intro R _ y₁ y₂ d hodd
  constructor
  · have e : (X + C y₂ : R[X]) = X - C (-y₂) := by rw [map_neg, sub_neg_eq_add]
    rw [e, dvd_iff_isRoot, IsRoot.def]
    have hP : (P 0 d y₁ y₂).eval (-y₂)
        = ∑ i ∈ Finset.range (d + 1), ((d.choose i : ℕ) : R) ^ 2 * y₂ ^ (d - i) * (-y₂) ^ i := by
      unfold P
      rw [zero_add, Finset.range_one, Finset.sum_singleton, eval_finset_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [zero_add, eval_mul, eval_C, eval_pow, eval_X, Nat.choose_self, Nat.sub_self,
        pow_zero, mul_one]
      push_cast
      ring
    rw [hP, OMA.sq487465 y₂ d hodd]
  · have e : (X + C y₁ : R[X]) = X - C (-y₁) := by rw [map_neg, sub_neg_eq_add]
    rw [e, dvd_iff_isRoot, IsRoot.def]
    have hP : (P d 0 y₁ y₂).eval (-y₁)
        = ∑ i ∈ Finset.range (d + 1), ((d.choose i : ℕ) : R) ^ 2 * y₁ ^ (d - i) * (-y₁) ^ i := by
      unfold P
      rw [eval_finset_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [zero_add, Finset.range_one, Finset.sum_singleton]
      simp only [add_zero, eval_mul, eval_C, eval_pow, eval_X, Nat.choose_self, Nat.sub_self,
        pow_zero, mul_one]
      push_cast
      ring
    rw [hP, OMA.sq487465 y₁ d hodd]
