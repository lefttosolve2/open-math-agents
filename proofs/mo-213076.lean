import OMAStatements.S_mo_213076

open scoped BigOperators
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_213076.main := by
  intro k n hkn
  have hL :
      (∑ i ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (n - k + 1),
          C ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ) * ((n - k).choose r : ℂ)) *
            X ^ (2 * i) * X ^ r : Polynomial ℂ) =
      (∑ i ∈ Finset.range (k + 1), C ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ)) * X ^ (2 * i)) *
        (∑ r ∈ Finset.range (n - k + 1), C (((n - k).choose r : ℂ)) * X ^ r) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [map_mul]
    ring
  have hR2 : (∑ r ∈ Finset.range (n - k + 1), C (((n - k).choose r : ℂ)) * X ^ r) =
      (1 + X) ^ (n - k) := by
    rw [add_comm 1 X, add_pow]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp
    ring
  have hexp_pos : (1 + C Complex.I * X : Polynomial ℂ) ^ k =
      ∑ m ∈ Finset.range (k + 1), C (Complex.I ^ m * (k.choose m : ℂ)) * X ^ m := by
    rw [add_comm 1 (C Complex.I * X), add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [mul_pow, one_pow, mul_one, ← map_pow, ← Polynomial.C_eq_natCast, map_mul]
    ring
  have hexp_neg : (1 - C Complex.I * X : Polynomial ℂ) ^ k =
      ∑ m ∈ Finset.range (k + 1), C ((-Complex.I) ^ m * (k.choose m : ℂ)) * X ^ m := by
    rw [sub_eq_add_neg, add_comm 1 (-(C Complex.I * X)), add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hneg : -(C Complex.I * X) = C (-Complex.I) * X := by simp
    rw [hneg]
    simp only [mul_pow, one_pow, mul_one, ← map_pow, ← Polynomial.C_eq_natCast, map_mul]
    ring
  have hsum_R1 : C (1 / 2 : ℂ) * ((1 + C Complex.I * X) ^ k + (1 - C Complex.I * X) ^ k) =
      ∑ m ∈ Finset.range (k + 1),
        (if Even m then C ((-1 : ℂ) ^ (m / 2) * (k.choose m : ℂ)) * X ^ m else 0) := by
    rw [hexp_pos, hexp_neg, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rcases Nat.even_or_odd m with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hev : Even (i + i) := ⟨i, rfl⟩
      simp only [if_pos hev]
      have h2i : (i + i) / 2 = i := by omega
      have hI1 : Complex.I ^ (i + i) = (-1 : ℂ) ^ i := by
        rw [← two_mul, pow_mul, Complex.I_sq]
      have hI2 : (-Complex.I) ^ (i + i) = (-1 : ℂ) ^ i := by
        rw [← two_mul, pow_mul, neg_sq, Complex.I_sq]
      rw [h2i, ← add_mul, ← map_add, ← mul_assoc, ← map_mul, hI1, hI2]
      congr 1
      congr 1
      ring
    · have hnot : ¬ Even (2 * i + 1) := by
        intro ⟨j, hj⟩
        omega
      simp only [if_neg hnot]
      have hI1 : Complex.I ^ (2 * i + 1) = (-1 : ℂ) ^ i * Complex.I := by
        rw [pow_succ, pow_mul, Complex.I_sq]
      have hI2 : (-Complex.I) ^ (2 * i + 1) = -((-1 : ℂ) ^ i * Complex.I) := by
        rw [pow_succ, pow_mul, neg_sq, Complex.I_sq]
        ring
      rw [← add_mul, ← map_add, ← mul_assoc, ← map_mul, hI1, hI2]
      simp
  have hL1 : (∑ i ∈ Finset.range (k + 1), C ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ)) * X ^ (2 * i)) =
      ∑ m ∈ Finset.range (k + 1),
        (if Even m then C ((-1 : ℂ) ^ (m / 2) * (k.choose m : ℂ)) * X ^ m else 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) (fun i => 2 * i ≤ k)]
    have hzero : (∑ i ∈ (Finset.range (k + 1)).filter (fun i => ¬ 2 * i ≤ k),
        C ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ)) * X ^ (2 * i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_filter] at hi
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    rw [hzero, add_zero, ← Finset.sum_filter]
    refine Finset.sum_bij (fun i _ => 2 * i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi ⊢
      exact ⟨by omega, even_two_mul i⟩
    · intro i₁ _ i₂ _ h
      omega
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_range] at hm
      rcases hm.2 with ⟨i, rfl⟩
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro i _
      have hdiv : (2 * i) / 2 = i := by omega
      rw [hdiv]
  rw [hL, hR2, hL1, ← hsum_R1]
