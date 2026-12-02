import OMAStatements.S_mo_487465
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487465.main := by
  intro R _ y₁ y₂ d hd
  have hS : (∑ i ∈ Finset.range (d + 1), ((-1 : ℤ)) ^ i * ((d.choose i : ℕ) : ℤ) ^ 2) = 0 := by
    have hrefl := Finset.sum_range_reflect
      (fun i => ((-1 : ℤ)) ^ i * ((d.choose i : ℕ) : ℤ) ^ 2) (d + 1)
    have hneg : ∑ j ∈ Finset.range (d + 1),
        ((-1 : ℤ)) ^ (d + 1 - 1 - j) * ((d.choose (d + 1 - 1 - j) : ℕ) : ℤ) ^ 2 =
        - ∑ j ∈ Finset.range (d + 1), ((-1 : ℤ)) ^ j * ((d.choose j : ℕ) : ℤ) ^ 2 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have e1 : d + 1 - 1 - j = d - j := by omega
      rw [e1, Nat.choose_symm hj']
      have h3 : ((-1 : ℤ)) ^ (d - j) * ((-1 : ℤ)) ^ j = -1 := by
        rw [← pow_add, Nat.sub_add_cancel hj', Odd.neg_one_pow hd]
      have h4 : ((-1 : ℤ)) ^ j * ((-1 : ℤ)) ^ j = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      have e2 : ((-1 : ℤ)) ^ (d - j) = - ((-1 : ℤ)) ^ j := by
        calc ((-1 : ℤ)) ^ (d - j) = ((-1 : ℤ)) ^ (d - j) * (((-1 : ℤ)) ^ j * ((-1 : ℤ)) ^ j) := by
              rw [h4, mul_one]
          _ = (((-1 : ℤ)) ^ (d - j) * ((-1 : ℤ)) ^ j) * ((-1 : ℤ)) ^ j := by ring
          _ = - ((-1 : ℤ)) ^ j := by rw [h3]; ring
      rw [e2]
      ring
    have hrefl' : ∑ j ∈ Finset.range (d + 1),
        ((-1 : ℤ)) ^ (d + 1 - 1 - j) * ((d.choose (d + 1 - 1 - j) : ℕ) : ℤ) ^ 2 =
        ∑ j ∈ Finset.range (d + 1), ((-1 : ℤ)) ^ j * ((d.choose j : ℕ) : ℤ) ^ 2 := hrefl
    rw [hneg] at hrefl'
    linarith
  have hSR : (∑ i ∈ Finset.range (d + 1), ((-1 : R)) ^ i * ((d.choose i : ℕ) : R) ^ 2) = 0 := by
    have h := congrArg (Int.cast : ℤ → R) hS
    push_cast at h
    exact h
  have hterm : ∀ (y : R) (x : ℕ), x ∈ Finset.range (d + 1) →
      ((d.choose x : ℕ) : R) * ((d.choose x : ℕ) : R) * y ^ (d - x) * (-y) ^ x =
        y ^ d * ((-1 : R) ^ x * ((d.choose x : ℕ) : R) ^ 2) := by
    intro y x hx
    have hx' : x ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    have e : y ^ d = y ^ (d - x) * y ^ x := by rw [← pow_add, Nat.sub_add_cancel hx']
    rw [e, neg_pow]
    ring
  constructor
  · have hroot : (OMA.S_mo_487465.P 0 d y₁ y₂).IsRoot (-y₂) := by
      unfold OMA.S_mo_487465.P
      simp only [Polynomial.IsRoot.def, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, zero_add, add_zero,
        Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_mul,
        Nat.cast_one, mul_one, pow_zero, Nat.sub_self]
      rw [Finset.sum_congr rfl (hterm y₂), ← Finset.mul_sum, hSR, mul_zero]
    have h := Polynomial.dvd_iff_isRoot.mpr hroot
    simpa using h
  · have hroot : (OMA.S_mo_487465.P d 0 y₁ y₂).IsRoot (-y₁) := by
      unfold OMA.S_mo_487465.P
      simp only [Polynomial.IsRoot.def, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, zero_add, add_zero,
        Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_mul,
        Nat.cast_one, mul_one, pow_zero, Nat.sub_self]
      rw [Finset.sum_congr rfl (hterm y₁), ← Finset.mul_sum, hSR, mul_zero]
    have h := Polynomial.dvd_iff_isRoot.mpr hroot
    simpa using h
