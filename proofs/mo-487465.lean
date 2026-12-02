import OMAStatements.S_mo_487465

open Polynomial

namespace OMA.X_mo_487465

theorem alt (d : ℕ) (hd : Odd d) :
    ∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i * ((d.choose i : ℤ) * (d.choose i : ℤ)) = 0 := by
  have hrefl := Finset.sum_range_reflect
    (fun i => (-1 : ℤ) ^ i * ((d.choose i : ℤ) * (d.choose i : ℤ))) (d + 1)
  have hneg : ∑ j ∈ Finset.range (d + 1),
      (fun i => (-1 : ℤ) ^ i * ((d.choose i : ℤ) * (d.choose i : ℤ))) (d + 1 - 1 - j) =
      -∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i * ((d.choose i : ℤ) * (d.choose i : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hjd : j ≤ d := by rw [Finset.mem_range] at hj; omega
    simp only
    rw [show d + 1 - 1 - j = d - j by omega, Nat.choose_symm hjd]
    have h1 : (-1 : ℤ) ^ (d - j) * (-1) ^ j = -1 := by
      rw [← pow_add, Nat.sub_add_cancel hjd, hd.neg_one_pow]
    have h2 : ((-1 : ℤ) ^ j) * ((-1) ^ j) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hpow : (-1 : ℤ) ^ (d - j) = -(-1) ^ j := by
      calc (-1 : ℤ) ^ (d - j) = (-1) ^ (d - j) * ((-1) ^ j * (-1) ^ j) := by rw [h2, mul_one]
        _ = -(-1) ^ j := by rw [← mul_assoc, h1]; ring
    rw [hpow]
    ring
  rw [hneg] at hrefl
  linarith

theorem key {R : Type} [CommRing R] (y : R) (d : ℕ) (hd : Odd d) :
    ∑ i ∈ Finset.range (d + 1), ((d.choose i : R) * (d.choose i : R)) * y ^ (d - i) * (-y) ^ i = 0 := by
  have h : ∀ i ∈ Finset.range (d + 1), ((d.choose i : R) * (d.choose i : R)) * y ^ (d - i) * (-y) ^ i =
      (((-1 : ℤ) ^ i * ((d.choose i : ℤ) * (d.choose i : ℤ)) : ℤ) : R) * y ^ d := by
    intro i hi
    have hid : i ≤ d := by rw [Finset.mem_range] at hi; omega
    push_cast
    rw [neg_pow, ← pow_sub_mul_pow y hid]
    ring
  rw [Finset.sum_congr rfl h, ← Finset.sum_mul, ← Int.cast_sum, alt d hd, Int.cast_zero, zero_mul]

end OMA.X_mo_487465

open OMA.X_mo_487465 in
theorem OMA.solution : type_of% @OMA.S_mo_487465.main := by
  intro R _ y₁ y₂ d hd
  have e1 : (X + C y₂ : R[X]) = X - C (-y₂) := by rw [map_neg, sub_neg_eq_add]
  have e2 : (X + C y₁ : R[X]) = X - C (-y₁) := by rw [map_neg, sub_neg_eq_add]
  rw [e1, e2, dvd_iff_isRoot, dvd_iff_isRoot]
  constructor
  · unfold OMA.S_mo_487465.P IsRoot
    simp only [zero_add, add_zero, Finset.sum_range_one, eval_finsetSum, eval_mul, eval_C, eval_pow,
      eval_X, Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, pow_zero, mul_one,
      one_mul, Nat.cast_mul, Nat.cast_one]
    rw [← key y₂ d hd]
  · unfold OMA.S_mo_487465.P IsRoot
    simp only [zero_add, add_zero, Finset.sum_range_one, eval_finsetSum, eval_mul, eval_C, eval_pow,
      eval_X, Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, pow_zero, mul_one,
      one_mul, Nat.cast_mul, Nat.cast_one]
    rw [← key y₁ d hd]
