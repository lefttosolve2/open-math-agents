import OMAStatements.S_mo_194409

open OMA.S_mo_194409


namespace OMA.S_mo_194409

lemma first_normSq (w : ℂ) (hw : w ^ 7 = 1) :
    ∃ n : ℕ, ‖w ^ 3 + w + 1‖ ^ 2 = (n : ℝ) := by
  by_cases hw1 : w = 1
  · subst w
    use 9
    norm_num
  · have hnorm : ‖w‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hw (by norm_num)
    have hconj : (starRingEnd ℂ) w = w⁻¹ := (Complex.inv_eq_conj hnorm).symm
    have hinv : w⁻¹ = w^6 := by
      apply inv_eq_of_mul_eq_one_right
      simpa [pow_succ'] using hw
    have hpow : ∀ a b : ℕ, a % 7 = b % 7 → w ^ a = w ^ b :=
      fun a b h => pow_eq_pow_of_modEq h hw
    have hprod : (w^3 + w + 1) * (w^4 + w^6 + 1) =
        3 + ∑ i ∈ Finset.range 6, w ^ (i+1) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ',
        Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ, Finset.sum_range_zero]
      simp only [Nat.zero_add]
      ring_nf
      rw [hpow 9 2 (by norm_num), hw]
      ring
    have hsum : ∑ i ∈ Finset.range 7, w ^ i = 0 := by
      rw [geom_sum_eq hw1, hw, sub_self, zero_div]
    have htail : ∑ i ∈ Finset.range 6, w ^ (i+1) = -1 := by
      have h := hsum
      rw [Finset.sum_range_succ'] at h
      simp only [pow_zero] at h
      linear_combination h
    have hcs : (Complex.normSq (w^3 + w + 1) : ℂ) = 2 := by
      rw [Complex.normSq_eq_conj_mul_self]
      simp only [map_add, map_pow, map_one, hconj, hinv]
      rw [mul_comm]
      rw [← pow_mul]
      rw [hpow 18 4 (by norm_num), hprod, htail]
      norm_num
    · use 2
      rw [Complex.sq_norm]
      exact_mod_cast hcs

lemma second_normSq (w : ℂ) (hw : w ^ 13 = 1) :
    ∃ n : ℕ, ‖w ^ 6 + w ^ 5 + w ^ 2 + 1‖ ^ 2 = (n : ℝ) := by
  by_cases hw1 : w = 1
  · subst w
    use 16
    norm_num
  · have hnorm : ‖w‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hw (by norm_num)
    have hconj : (starRingEnd ℂ) w = w⁻¹ := (Complex.inv_eq_conj hnorm).symm
    have hinv : w⁻¹ = w^12 := by
      apply inv_eq_of_mul_eq_one_right
      simpa [pow_succ'] using hw
    have hpow : ∀ a b : ℕ, a % 13 = b % 13 → w ^ a = w ^ b :=
      fun a b h => pow_eq_pow_of_modEq h hw
    have hprod : (w^6 + w^5 + w^2 + 1) * (w^7 + w^8 + w^11 + 1) =
        4 + ∑ i ∈ Finset.range 12, w ^ (i+1) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ',
        Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ',
        Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ',
        Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ, Finset.sum_range_zero]
      simp only [Nat.zero_add]
      ring_nf
      rw [hpow 14 1 (by norm_num), hpow 16 3 (by norm_num),
        hpow 17 4 (by norm_num), hw]
      ring
    have hsum : ∑ i ∈ Finset.range 13, w ^ i = 0 := by
      rw [geom_sum_eq hw1, hw, sub_self, zero_div]
    have htail : ∑ i ∈ Finset.range 12, w ^ (i+1) = -1 := by
      have h := hsum
      rw [Finset.sum_range_succ'] at h
      simp only [pow_zero] at h
      linear_combination h
    have hcs : (Complex.normSq (w^6 + w^5 + w^2 + 1) : ℂ) = 3 := by
      rw [Complex.normSq_eq_conj_mul_self]
      simp only [map_add, map_pow, map_one, hconj, hinv]
      rw [mul_comm]
      rw [← pow_mul, ← pow_mul, ← pow_mul]
      rw [hpow 72 7 (by norm_num), hpow 60 8 (by norm_num),
        hpow 24 11 (by norm_num), hprod, htail]
      norm_num
    · use 3
      rw [Complex.sq_norm]
      exact_mod_cast hcs

end OMA.S_mo_194409

theorem OMA.solution : type_of% @OMA.S_mo_194409.main := by
  constructor
  · intro w hw
    exact first_normSq w hw
  · intro w hw
    exact second_normSq w hw
