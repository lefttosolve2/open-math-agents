-- Adapted from lefttosolve2/open-math-agents#87822 (Apache-2.0); modified.
import OMAStatements.S_mo_213076

open Polynomial

namespace OMA.Am81

lemma sum_even_odd {R : Type*} [AddCommMonoid R] (f : ℕ → R) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m), f j = ∑ i ∈ Finset.range m, (f (2 * i) + f (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ _ m]
    abel

lemma key (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), C ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ)) * (X : Polynomial ℂ) ^ (2 * i)
      = C (1 / 2 : ℂ) * ((1 + C Complex.I * X) ^ k + (1 - C Complex.I * X) ^ k) := by
  have a := add_pow (C Complex.I * (X : Polynomial ℂ)) 1 k
  have b := add_pow (-(C Complex.I * (X : Polynomial ℂ))) 1 k
  have h1 : (1 + C Complex.I * (X : Polynomial ℂ)) ^ k + (1 - C Complex.I * X) ^ k
      = ∑ j ∈ Finset.range (k + 1),
          C ((Complex.I ^ j + (-Complex.I) ^ j) * (k.choose j : ℂ)) * (X : Polynomial ℂ) ^ j := by
    rw [add_comm 1, sub_eq_add_neg, add_comm 1 (-(C Complex.I * X)), a, b, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [one_pow, mul_one, map_mul, map_add, map_pow, map_neg, map_natCast]
    ring
  set g : ℕ → Polynomial ℂ := fun j =>
    C ((Complex.I ^ j + (-Complex.I) ^ j) * (k.choose j : ℂ)) * (X : Polynomial ℂ) ^ j with hg
  have h2 : ∑ j ∈ Finset.range (k + 1), g j = ∑ j ∈ Finset.range (2 * (k + 1)), g j := by
    apply Finset.sum_subset
    · intro j hj; simp at hj ⊢; omega
    · intro j _ hj
      have : k < j := by simpa using hj
      simp [hg, Nat.choose_eq_zero_of_lt this]
  have h3 : ∀ i, g (2 * i + 1) = 0 := by
    intro i
    have : (-Complex.I) ^ (2 * i + 1) = -(Complex.I ^ (2 * i + 1)) :=
      Odd.neg_pow ⟨i, rfl⟩ _
    simp only [hg]
    rw [this]
    simp
  have h4 : ∀ i, g (2 * i) = 2 * C ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ)) * (X : Polynomial ℂ) ^ (2 * i) := by
    intro i
    have e1 : Complex.I ^ (2 * i) = (-1) ^ i := by rw [pow_mul, Complex.I_sq]
    have e2 : (-Complex.I) ^ (2 * i) = (-1) ^ i := by rw [pow_mul, neg_sq, Complex.I_sq]
    simp only [hg]
    rw [e1, e2, ← two_mul]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    have : (C (2 : ℂ)) = (2 : Polynomial ℂ) := map_ofNat C 2
    rw [this]; ring
  rw [h1, show ∑ j ∈ Finset.range (k + 1),
      C ((Complex.I ^ j + (-Complex.I) ^ j) * (k.choose j : ℂ)) * (X : Polynomial ℂ) ^ j
      = ∑ j ∈ Finset.range (k + 1), g j from rfl, h2, sum_even_odd]
  simp only [h3, add_zero, h4]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (C (1 / 2 : ℂ)) * 2 = (1 : Polynomial ℂ) := by
    rw [← C_ofNat, ← C_mul]; norm_num
  calc _ = (C (1 / 2 : ℂ) * 2) * (C ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ)) * (X : Polynomial ℂ) ^ (2 * i)) := by
        rw [this]; ring
    _ = _ := by ring

end OMA.Am81

open OMA.S_mo_213076 in
theorem OMA.solution : type_of% @OMA.S_mo_213076.main := by
  intro k n hkn
  have e : ∀ i ∈ Finset.range (k + 1),
      ∑ r ∈ Finset.range (n - k + 1),
        C ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ) * ((n - k).choose r : ℂ)) * (X : Polynomial ℂ) ^ (2 * i) * X ^ r
      = C ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ)) * X ^ (2 * i) * (1 + X) ^ (n - k) := by
    intro i _
    rw [add_comm 1 X, add_pow]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [one_pow, mul_one, map_mul, map_natCast]
    ring
  rw [Finset.sum_congr rfl e, ← Finset.sum_mul]
  have := OMA.Am81.key k
  rw [this]
