import OMAStatements.S_mo_432192

open OMA.S_mo_432192 PowerSeries Matrix

theorem OMA.solution : type_of% @OMA.S_mo_432192.main := by
  intro R _ f g u hf hu hg n
  obtain ⟨q, hq⟩ := X_dvd_iff.2 hf
  have e (i j : ℕ) : coeff j (f ^ i) = if i ≤ j then coeff (j - i) (q ^ i) else 0 := by
    rw [hq, mul_pow, coeff_X_pow_mul']
  rw [← det_apply, board]
  simp only [← coeff_pow]
  rw [show (fun j : Fin _ => coeff j X) = ∑ i : Fin (n+1), coeff i g • fun j : Fin _ => coeff j (f ^ i.1) by
    ext j
    rw [← hg, coeff_subst' (.of_constantCoeff_zero' hf), finsum_eq_sum_of_support_subset (s := .range (n+1)), Finset.sum_range]
    · simp
    · exact fun i hi => Finset.mem_range.2 (not_le.1 fun h => hi (by simp [e]; omega))]
  erw [det_updateRow_sum, det_of_isUpperTriangular]
  · simp [hq] at hu
    simp [e, hu, Finset.prod_pow_eq_pow_sum, mul_left_comm, ← mul_pow]
  · exact fun i j h => (e _ _).trans (if_neg (not_le.2 h))
