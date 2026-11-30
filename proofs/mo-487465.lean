import OMAStatements.S_mo_487465
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.LinearCombination

-- With one degree 0 the polynomial is Q(x) = ∑ C(d,i)^2 y^(d-i) x^i, and Q(-y) = y^d ∑ (-1)^i
-- C(d,i)^2, which vanishes for odd d: the reflection i ↦ d - i negates each term.

namespace OMA.P487465

open Polynomial OMA.S_mo_487465

theorem alt_sum (d : ℕ) (hd : Odd d) :
    ∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i * (d.choose i : ℤ) ^ 2 = 0 := by
  have h := Finset.sum_range_reflect (fun i => (-1 : ℤ) ^ i * (d.choose i : ℤ) ^ 2) (d + 1)
  have h2 : ∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ (d + 1 - 1 - j) * (d.choose (d + 1 - 1 - j) : ℤ) ^ 2
      = -∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i * (d.choose i : ℤ) ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [show d + 1 - 1 - j = d - j by omega, Nat.choose_symm hj']
    have e : (-1 : ℤ) ^ (d - j) * (-1) ^ j = -1 := by
      rw [← pow_add, Nat.sub_add_cancel hj', hd.neg_one_pow]
    have hsq : ((-1 : ℤ) ^ j) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; simp
    have e2 : (-1 : ℤ) ^ (d - j) = -(-1) ^ j := by
      linear_combination ((-1 : ℤ) ^ j) * e - ((-1 : ℤ) ^ (d - j)) * hsq
    rw [e2]; ring
  linarith

theorem eval_Q {R : Type} [CommRing R] (y : R) (d : ℕ) (hd : Odd d) :
    ∑ i ∈ Finset.range (d + 1), ((d.choose i * d.choose i : ℕ) : R) * y ^ (d - i) * (-y) ^ i
      = 0 := by
  have : ∀ i ∈ Finset.range (d + 1),
      ((d.choose i * d.choose i : ℕ) : R) * y ^ (d - i) * (-y) ^ i
        = (((-1 : ℤ) ^ i * (d.choose i : ℤ) ^ 2 : ℤ) : R) * y ^ d := by
    intro i hi
    have hi' : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show y ^ d = y ^ (d - i) * y ^ i by rw [← pow_add, Nat.sub_add_cancel hi'], neg_pow]
    push_cast
    ring
  rw [Finset.sum_congr rfl this, ← Finset.sum_mul, ← Int.cast_sum, alt_sum d hd]
  simp

end OMA.P487465

open Polynomial OMA.S_mo_487465 OMA.P487465 in
theorem OMA.solution : type_of% @OMA.S_mo_487465.main := by
  intro R _ y₁ y₂ d hd
  constructor
  · rw [show X + C y₂ = X - C (-y₂) by simp [sub_eq_add_neg], dvd_iff_isRoot, IsRoot, P,
      eval_finset_sum, Finset.sum_range_one, eval_finset_sum]
    rw [← eval_Q y₂ d hd]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  · rw [show X + C y₁ = X - C (-y₁) by simp [sub_eq_add_neg], dvd_iff_isRoot, IsRoot, P,
      eval_finset_sum]
    rw [← eval_Q y₁ d hd]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
