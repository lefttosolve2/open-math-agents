import OMAStatements.S_mo_194409

private lemma conj_pow_of_pow_eq_one {w : ℂ} {k m : ℕ} (hk : 0 < k) (hm : m ≤ k) (hw : w ^ k = 1) :
    starRingEnd ℂ (w ^ m) = w ^ (k - m) := by
  have hnorm : ‖w‖ = 1 := by
    have h1 : ‖w‖ ^ k = 1 := by simpa [norm_pow] using congrArg norm hw
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd h1 (ne_of_lt (pow_lt_one₀ (norm_nonneg w) hlt hk.ne'))
    · exact absurd h1 (ne_of_gt (one_lt_pow₀ hgt hk.ne'))
  have hmul : w ^ m * starRingEnd ℂ (w ^ m) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hnorm]; simp
  have hmul2 : w ^ m * w ^ (k - m) = 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hm, hw]
  have hwm0 : w ^ m ≠ 0 := pow_ne_zero m (fun h => by simp [h, hk.ne'] at hw)
  exact mul_left_cancel₀ hwm0 (hmul.trans hmul2.symm)

theorem OMA.solution : type_of% @OMA.S_mo_194409.main := by
  constructor
  · intro w hw
    by_cases h1 : w = 1
    · subst h1; refine ⟨9, ?_⟩; norm_num
    · refine ⟨2, ?_⟩
      have hc1 : starRingEnd ℂ w = w ^ 6 := by simpa using conj_pow_of_pow_eq_one (m := 1) (by decide) (by decide) hw
      have hc3 : starRingEnd ℂ (w ^ 3) = w ^ 4 := conj_pow_of_pow_eq_one (m := 3) (by decide) (by decide) hw
      have hsum : 1 + w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6 = 0 := by
        have hfac : (w - 1) * (1 + w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6) = w ^ 7 - 1 := by ring
        rw [hw, sub_self] at hfac
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h1)
      have hsq : ((‖w ^ 3 + w + 1‖ ^ 2 : ℝ) : ℂ) = 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        simp only [map_add, map_one, hc1, hc3]
        linear_combination (w ^ 2 + 2) * hw + hsum
      exact_mod_cast hsq
  · intro w hw
    by_cases h1 : w = 1
    · subst h1; refine ⟨16, ?_⟩; norm_num
    · refine ⟨3, ?_⟩
      have hc2 : starRingEnd ℂ (w ^ 2) = w ^ 11 := conj_pow_of_pow_eq_one (m := 2) (by decide) (by decide) hw
      have hc5 : starRingEnd ℂ (w ^ 5) = w ^ 8 := conj_pow_of_pow_eq_one (m := 5) (by decide) (by decide) hw
      have hc6 : starRingEnd ℂ (w ^ 6) = w ^ 7 := conj_pow_of_pow_eq_one (m := 6) (by decide) (by decide) hw
      have hsum : 1 + w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6 +
          w ^ 7 + w ^ 8 + w ^ 9 + w ^ 10 + w ^ 11 + w ^ 12 = 0 := by
        have hfac : (w - 1) * (1 + w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6 +
            w ^ 7 + w ^ 8 + w ^ 9 + w ^ 10 + w ^ 11 + w ^ 12) = w ^ 13 - 1 := by ring
        rw [hw, sub_self] at hfac
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h1)
      have hsq : ((‖w ^ 6 + w ^ 5 + w ^ 2 + 1‖ ^ 2 : ℝ) : ℂ) = 3 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        simp only [map_add, map_one, hc2, hc5, hc6]
        linear_combination (w ^ 4 + w ^ 3 + w + 3) * hw + hsum
      exact_mod_cast hsq
