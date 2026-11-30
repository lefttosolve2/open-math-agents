import OMAStatements.S_mo_109968

open Polynomial

private lemma exists_candidate_root_of_splits {p : ℚ[X]} (hp : p.Splits)
    (hd : p.natDegree ≠ 0) :
    ∃ r : ℚ, OMA.S_mo_109968.candidate p r ∧ p.eval r = 0 := by
  by_cases h0 : p.coeff 0 = 0
  · refine ⟨0, ?_, ?_⟩
    · simp [OMA.S_mo_109968.candidate, h0]
    · simpa [coeff_zero_eq_eval_zero] using h0
  · obtain ⟨r, hr⟩ := hp.exists_eval_eq_zero (degree_ne_of_natDegree_ne hd)
    refine ⟨r, ?_, hr⟩
    simp only [OMA.S_mo_109968.candidate, h0, ↓reduceIte]
    have haeval : aeval r (IsLocalization.integerNormalization (nonZeroDivisors ℤ) p) = 0 := by
      refine IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ) p ?_
      simpa [aeval_def, eval₂_eq_eval_map] using hr
    refine ⟨IsFractionRing.num ℤ r, (IsFractionRing.den ℤ r : ℤ),
      num_dvd_of_is_root haeval, den_dvd_of_is_root haeval,
      nonZeroDivisors.coe_ne_zero _, ?_⟩
    simpa using (IsFractionRing.mk'_num_den' ℤ r).symm

theorem OMA.solution : type_of% @OMA.S_mo_109968.main := by
  intro p
  generalize hd : p.natDegree = n
  induction n generalizing p with
  | zero =>
    exact ⟨fun _ => hd, fun _ => Splits.of_natDegree_eq_zero hd⟩
  | succ n ih =>
    have hq_deg : ∀ r : ℚ, (p /ₘ (X - C r)).natDegree = n := fun r => by
      rw [natDegree_divByMonic p (monic_X_sub_C r), natDegree_X_sub_C, hd]
      omega
    constructor
    · intro hp
      obtain ⟨r, hcand, hr⟩ := exists_candidate_root_of_splits hp (by omega)
      have hmul : (X - C r) * (p /ₘ (X - C r)) = p :=
        (mul_divByMonic_eq_iff_isRoot (p := p) (a := r)).mpr hr
      have hq_splits : (p /ₘ (X - C r)).Splits :=
        splits_X_sub_C_mul_iff.mp (hmul.symm ▸ hp)
      exact ⟨r, hcand, hr, (ih _ (hq_deg r)).mp hq_splits⟩
    · rintro ⟨r, _, hr, hq⟩
      have hmul : (X - C r) * (p /ₘ (X - C r)) = p :=
        (mul_divByMonic_eq_iff_isRoot (p := p) (a := r)).mpr hr
      have hq_splits : (p /ₘ (X - C r)).Splits := (ih _ (hq_deg r)).mpr hq
      exact hmul ▸ splits_X_sub_C_mul_iff.mpr hq_splits
