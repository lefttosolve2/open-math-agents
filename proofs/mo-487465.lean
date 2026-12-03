import OMAStatements.S_mo_487465

open Polynomial OMA.S_mo_487465 in
theorem OMA.solution : type_of% @OMA.S_mo_487465.main := by
  have hsum : ∀ d : ℕ, Odd d →
      ∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i * ((d.choose i : ℤ) * d.choose i) = 0 := by
    intro d hd
    have hr : ∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i * ((d.choose i : ℤ) * d.choose i) =
        -∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i * ((d.choose i : ℤ) * d.choose i) := by
      conv_lhs => rw [← Finset.sum_range_reflect]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [show d + 1 - 1 - i = d - i by omega, Nat.choose_symm hi']
      have h1 : (-1 : ℤ) ^ (d - i) * (-1) ^ i = -1 := by
        rw [← pow_add, Nat.sub_add_cancel hi', hd.neg_one_pow]
      have h2 : ((-1 : ℤ) ^ i) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; simp
      linear_combination (((d.choose i : ℤ) * d.choose i)) *
        (((-1 : ℤ) ^ i) * h1 - ((-1 : ℤ) ^ (d - i)) * h2)
    linarith
  have key : ∀ (R : Type) [CommRing R] (y : R) (d : ℕ), Odd d →
      ∑ i ∈ Finset.range (d + 1), ((d.choose i : R) * d.choose i) * y ^ (d - i) * (-y) ^ i = 0 := by
    intro R _ y d hd
    have e : ∀ i ∈ Finset.range (d + 1),
        ((d.choose i : R) * d.choose i) * y ^ (d - i) * (-y) ^ i =
          (((-1 : ℤ) ^ i * ((d.choose i : ℤ) * d.choose i) : ℤ) : R) * y ^ d := by
      intro i hi
      have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [neg_pow, show y ^ d = y ^ (d - i) * y ^ i by rw [← pow_add, Nat.sub_add_cancel hi']]
      push_cast
      ring
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, ← Int.cast_sum, hsum d hd]
    simp
  intro R _ y₁ y₂ d hd
  constructor
  · rw [show X + C y₂ = X - C (-y₂) by simp [sub_eq_add_neg], dvd_iff_isRoot, IsRoot,
      P, eval_finset_sum]
    simp [eval_finset_sum]
    exact key R y₂ d hd
  · rw [show X + C y₁ = X - C (-y₁) by simp [sub_eq_add_neg], dvd_iff_isRoot, IsRoot,
      P, eval_finset_sum]
    simp [eval_finset_sum]
    exact key R y₁ d hd
