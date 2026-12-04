import OMAStatements.S_mo_487465
import Mathlib

open Polynomial

theorem OMA.alt_int (d : ℕ) (hd : Odd d) :
    ∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i * ((d.choose i : ℤ)) ^ 2 = 0 := by
  have h := Finset.sum_range_reflect (fun i => (-1 : ℤ) ^ i * ((d.choose i : ℤ)) ^ 2) (d + 1)
  have h2 : ∑ j ∈ Finset.range (d + 1),
      (-1 : ℤ) ^ (d + 1 - 1 - j) * ((d.choose (d + 1 - 1 - j) : ℤ)) ^ 2
      = ∑ j ∈ Finset.range (d + 1), -((-1 : ℤ) ^ j * ((d.choose j : ℤ)) ^ 2) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have e : d + 1 - 1 - j = d - j := by omega
    rw [e, Nat.choose_symm hj']
    have h4 : (-1 : ℤ) ^ (d - j) * (-1) ^ j = -1 := by
      rw [← pow_add, Nat.sub_add_cancel hj', hd.neg_one_pow]
    have h3 : (-1 : ℤ) ^ j * (-1) ^ j = 1 := by
      rw [← mul_pow]; simp
    have h5 : (-1 : ℤ) ^ (d - j) = -(-1) ^ j := by
      calc (-1 : ℤ) ^ (d - j) = (-1 : ℤ) ^ (d - j) * ((-1) ^ j * (-1) ^ j) := by rw [h3, mul_one]
        _ = ((-1 : ℤ) ^ (d - j) * (-1) ^ j) * (-1) ^ j := by ring
        _ = -(-1) ^ j := by rw [h4]; ring
    rw [h5]; ring
  rw [Finset.sum_neg_distrib] at h2
  linarith

theorem OMA.alt_sq (R : Type) [CommRing R] (d : ℕ) (hd : Odd d) (y : R) :
    ∑ i ∈ Finset.range (d + 1), ((d.choose i : ℕ) : R) ^ 2 * y ^ (d - i) * (-y) ^ i = 0 := by
  have h : ∑ i ∈ Finset.range (d + 1), ((d.choose i : ℕ) : R) ^ 2 * y ^ (d - i) * (-y) ^ i
      = y ^ d * ((∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i * ((d.choose i : ℤ)) ^ 2 : ℤ) : R) := by
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have e : y ^ d = y ^ (d - i) * y ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
    rw [e, neg_pow]; ring
  rw [h, OMA.alt_int d hd]; simp

theorem OMA.solution : type_of% @OMA.S_mo_487465.main := by
  intro R _ y₁ y₂ d hd
  constructor
  · have e : (X + C y₂ : R[X]) = X - C (-y₂) := by simp
    rw [e, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    simp only [OMA.S_mo_487465.P]
    rw [← OMA.alt_sq R d hd y₂]
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    simp
    ring
  · have e : (X + C y₁ : R[X]) = X - C (-y₁) := by simp
    rw [e, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    simp only [OMA.S_mo_487465.P]
    rw [← OMA.alt_sq R d hd y₁]
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    simp
    ring
