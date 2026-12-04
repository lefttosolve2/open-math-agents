import OMAStatements.S_mo_450807

theorem OMA.solution : type_of% @OMA.S_mo_450807.main := by
  constructor
  · intro f hf x
    have hq : ∀ q : ℚ, f (q : ℝ) = q * f 1 := by
      intro q
      rw [← Rat.smul_one_eq_cast, map_smul, Rat.smul_def, Rat.smul_one_eq_cast]
    have hf1 : 0 ≤ f 1 := by
      have := hf (zero_le_one : (0 : ℝ) ≤ 1); simpa using this
    apply le_antisymm
    · by_contra hcon
      push Not at hcon
      rcases eq_or_lt_of_le hf1 with h0 | hpos
      · obtain ⟨r, hr⟩ := exists_rat_gt x
        have := hf hr.le
        rw [hq, ← h0, mul_zero] at this
        rw [← h0, mul_zero] at hcon
        linarith
      · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show x < f x / f 1 by rwa [lt_div_iff₀ hpos])
        have := hf hr1.le
        rw [hq] at this
        rw [lt_div_iff₀ hpos] at hr2
        linarith
    · by_contra hcon
      push Not at hcon
      rcases eq_or_lt_of_le hf1 with h0 | hpos
      · obtain ⟨r, hr⟩ := exists_rat_lt x
        have := hf hr.le
        rw [hq, ← h0, mul_zero] at this
        rw [← h0, mul_zero] at hcon
        linarith
      · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show f x / f 1 < x by rwa [div_lt_iff₀ hpos])
        have := hf hr2.le
        rw [hq] at this
        rw [div_lt_iff₀ hpos] at hr1
        linarith
  · set p : Submodule ℚ ℝ := Submodule.span ℚ {(1 : ℝ)}
    have hx : Real.sqrt 2 ∉ p := by
      intro h
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
      apply irrational_sqrt_two
      exact ⟨a, by rw [← ha, Rat.smul_one_eq_cast]⟩
    obtain ⟨φ, hφx, hφp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
    refine ⟨0, (Algebra.linearMap ℚ ℝ).comp φ, fun q => ?_, ?_⟩
    · have hmem : (q : ℝ) ∈ p := by
        rw [← Rat.smul_one_eq_cast]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      have : φ (q : ℝ) ∈ p.map φ := Submodule.mem_map_of_mem hmem
      rw [hφp, Submodule.mem_bot] at this
      simp [this]
    · simp only [LinearMap.zero_apply, LinearMap.coe_comp, Function.comp_apply,
        Algebra.linearMap_apply]
      intro h
      apply hφx
      have h' : (algebraMap ℚ ℝ) (φ (Real.sqrt 2)) = 0 := h.symm
      simpa using h'
