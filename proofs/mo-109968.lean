import OMAStatements.S_mo_109968

open Polynomial OMA.S_mo_109968

private theorem findCandidate {p : ℚ[X]} (h : p.Splits) (hd : p.natDegree ≠ 0) :
    ∃ r, candidate p r ∧ p.eval r = 0 := by
  by_cases hz : p.coeff 0 = 0
  · exact ⟨0, by simp [candidate, hz], by simpa [coeff_zero_eq_eval_zero] using hz⟩
  obtain ⟨r, hr⟩ := h.exists_eval_eq_zero (degree_ne_of_natDegree_ne hd)
  refine ⟨r, ?_, hr⟩
  simp only [candidate, if_neg hz]
  have hae : aeval r (IsLocalization.integerNormalization (nonZeroDivisors ℤ) p) = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero _ _ (by simpa using hr)
  refine ⟨IsFractionRing.num ℤ r, IsFractionRing.den ℤ r, num_dvd_of_is_root hae,
    den_dvd_of_is_root hae, nonZeroDivisors.coe_ne_zero _, ?_⟩
  exact (IsFractionRing.mk'_num_den' ℤ r).symm

theorem OMA.solution : type_of% @OMA.S_mo_109968.main := by
  intro p
  generalize hd : p.natDegree = n
  induction n generalizing p with
  | zero => exact ⟨fun _ => hd, fun _ => Splits.of_natDegree_eq_zero hd⟩
  | succ n ih =>
    have step (r : ℚ) : (p /ₘ (X - C r)).natDegree = n := by
      rw [natDegree_divByMonic _ (monic_X_sub_C r), natDegree_X_sub_C, hd]
      omega
    constructor
    · intro h
      obtain ⟨r, hc, hr⟩ := findCandidate h (by omega)
      have he := (mul_divByMonic_eq_iff_isRoot (p := p) (a := r)).2 hr
      refine ⟨r, hc, hr, (ih _ (step r)).1 ?_⟩
      exact splits_X_sub_C_mul_iff.mp (he.symm ▸ h)
    · rintro ⟨r, _, hr, hq⟩
      have he := (mul_divByMonic_eq_iff_isRoot (p := p) (a := r)).2 hr
      exact he ▸ (Splits.X_sub_C r).mul ((ih _ (step r)).2 hq)
