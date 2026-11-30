import OMAStatements.S_mo_88524

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_88524.main := by
  intro p d hp hd
  refine ⟨?_, ?_⟩
  · have hX : (X : ℤ[X]) * X ^ (d - 1) = X ^ d := by
      rw [← pow_succ']; congr 1; omega
    have hs : (∑ i ∈ Finset.range d, C ((p : ℤ) ^ i) * X ^ i) =
        ∑ i ∈ Finset.range d, (C (p : ℤ) * X) ^ i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_pow, C_pow]
    rw [hs, mul_neg_geom_sum, mul_assoc, hX, mul_pow, C_pow]
    ring
  · intro U V hUV
    have key : ∀ i, coeff U (i + 1) - p * coeff U i + (p : ℤ) ^ d * coeff V i = 0 := by
      intro i
      have := congrArg (fun q => coeff q (i + 1)) hUV
      simp only [sub_mul, one_mul, add_mul, mul_assoc, coeff_add, coeff_sub, coeff_C_mul,
        coeff_X_mul, coeff_one] at this
      simpa using this
    have h0 : coeff U 0 = 1 := by
      have := congrArg (fun q => coeff q 0) hUV
      simp only [sub_mul, one_mul, mul_assoc, coeff_add, coeff_sub, coeff_C_mul,
        coeff_X_mul_zero, coeff_one_zero, mul_zero, sub_zero, add_zero] at this
      exact this
    have hind : ∀ i, i < d → ∃ t : ℤ, coeff U i = (p : ℤ) ^ i + (p : ℤ) ^ d * t := by
      intro i
      induction i with
      | zero => intro _; exact ⟨0, by rw [h0]; ring⟩
      | succ i ih =>
        intro hi
        obtain ⟨t, ht⟩ := ih (by omega)
        refine ⟨p * t - coeff V i, ?_⟩
        have := key i
        rw [ht] at this
        linear_combination this
    have hne : coeff U (d - 1) ≠ 0 := by
      obtain ⟨t, ht⟩ := hind (d - 1) (by omega)
      rw [ht]
      intro h
      have hp' : (p : ℤ) ^ d = (p : ℤ) ^ (d - 1) * p := by
        rw [← pow_succ]; congr 1; omega
      rw [hp'] at h
      have hpos : (p : ℤ) ^ (d - 1) ≠ 0 := pow_ne_zero _ (by omega)
      have : (p : ℤ) ^ (d - 1) * (1 + p * t) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h1 | h1
      · exact hpos h1
      · have : (p : ℤ) ∣ 1 := ⟨-t, by linarith⟩
        have := Int.eq_one_of_dvd_one (by omega) this
        omega
    have hU : d - 1 ≤ U.natDegree := le_natDegree_of_ne_zero hne
    refine ⟨hU, ?_⟩
    set N := U.natDegree
    have hlead : coeff U N ≠ 0 := by
      have hU0 : U ≠ 0 := by
        intro h; rw [h, coeff_zero] at hne; exact hne rfl
      exact mt leadingCoeff_eq_zero.mp hU0
    have hk := key N
    rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self N)] at hk
    have hV : coeff V N ≠ 0 := by
      intro h
      rw [h] at hk
      have : (p : ℤ) * coeff U N = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h1
      · omega
      · exact hlead h1
    exact le_trans hU (le_natDegree_of_ne_zero hV)
