import OMAStatements.S_mo_282661

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_282661.main := by
  let D (x t : ℝ) := x^2 + (1 - x^2) * Real.exp (-2 * t)
  let y (x t : ℝ) := x / Real.sqrt (D x t)
  have hD (x t : ℝ) (ht : 0 ≤ t) : 0 < D x t := by
    have hE := Real.exp_pos (-2 * t)
    have hle : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hnon := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hle)
    dsimp [D]
    linarith
  refine ⟨y, ?_, ?_, ?_⟩
  · intro x
    have h : D x 0 = 1 := by simp [D]
    simp [y, h]
  · intro x t ht
    have hlin : HasDerivAt (fun u : ℝ => -2 * u) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2)
    have hder : HasDerivAt (D x) ((1 - x^2) * (Real.exp (-2 * t) * -2)) t :=
      (hlin.exp.const_mul (1 - x^2)).const_add (x^2)
    have hpos := hD x t ht
    have hsq : (Real.sqrt (D x t))^2 = D x t := Real.sq_sqrt hpos.le
    have hnz : Real.sqrt (D x t) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have he :
        y x t - (y x t)^3 =
          (0 * Real.sqrt (D x t) - x * ((1 - x^2) *
            (Real.exp (-2 * t) * -2) / (2 * Real.sqrt (D x t)))) /
              (Real.sqrt (D x t))^2 := by
      dsimp [y]
      field_simp
      have hn : (-2 : ℝ) * t = -(2 * t) := by ring
      linear_combination x * (hsq.trans (show D x t =
        x^2 + (1 - x^2) * Real.exp (-(2 * t)) by simp [D, hn]))
    rw [he]
    exact (hasDerivAt_const t x).div (hder.sqrt hpos.ne') hnz
  · intro ε hε
    have hcont : Continuous fun x => y x 1 := by
      apply Continuous.div continuous_id (Real.continuous_sqrt.comp ?_)
        (fun x => (Real.sqrt_pos.2 (hD x 1 zero_le_one)).ne')
      dsimp [D]
      fun_prop
    have hE : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hneg : y (-1/2) 1 < -1/2 := by
      have hh := hD (-1/2) 1 zero_le_one
      have hq : Real.sqrt (D (-1/2) 1) < 1 := by
        apply (Real.sqrt_lt' zero_lt_one).mpr
        norm_num [D]
        linarith
      apply (div_lt_iff₀ (Real.sqrt_pos.2 hh)).mpr
      linarith
    have htwo : y 2 1 < 2 := by
      have hh := hD 2 1 zero_le_one
      have hq : 1 < Real.sqrt (D 2 1) := by
        apply (Real.lt_sqrt zero_le_one).mpr
        norm_num [D]
        linarith
      apply (div_lt_iff₀ (Real.sqrt_pos.2 hh)).mpr
      linarith
    have hminus : y (-1) 1 = -1 := by norm_num [y, D]
    have hplus : y 1 1 = 1 := by norm_num [y, D]
    let c := min ε (min (-1/2 - y (-1/2) 1) (2 - y 2 1)) / 2
    have hp : 0 < c := div_pos (lt_min hε (lt_min (sub_pos.mpr hneg) (sub_pos.mpr htwo))) (by norm_num)
    have hlt : c < ε := by
      have := min_le_left ε (min (-1/2 - y (-1/2) 1) (2 - y 2 1))
      dsimp [c]
      linarith
    have hc₁ : c ≤ -1/2 - y (-1/2) 1 := by
      have hh := (min_le_right ε (min (-1/2 - y (-1/2) 1) (2 - y 2 1))).trans
        (min_le_left _ _)
      dsimp [c] at hp ⊢
      linarith
    have hc₂ : c ≤ 2 - y 2 1 := by
      have hh := (min_le_right ε (min (-1/2 - y (-1/2) 1) (2 - y 2 1))).trans
        (min_le_right _ _)
      dsimp [c] at hp ⊢
      linarith
    let f (x : ℝ) := y x 1 + c - x
    have hf : Continuous f := (hcont.add continuous_const).sub continuous_id
    obtain ⟨a, ha, hfa⟩ := intermediate_value_Icc' (a := (-1 : ℝ)) (b := -1/2)
      (by norm_num) hf.continuousOn (show 0 ∈ Set.Icc (f (-1/2)) (f (-1)) from
        ⟨by dsimp [f]; linarith, by dsimp [f]; rw [hminus]; linarith⟩)
    obtain ⟨b, hb, hfb⟩ := intermediate_value_Icc' (a := (1 : ℝ)) (b := 2)
      (by norm_num) hf.continuousOn (show 0 ∈ Set.Icc (f 2) (f 1) from
        ⟨by dsimp [f]; linarith, by dsimp [f]; rw [hplus]; linarith⟩)
    refine ⟨c, hp, hlt, Measure.dirac a, Measure.dirac b, inferInstance, inferInstance, ?_, ?_, ?_⟩
    · intro h
      have hne : a ≠ b := by
        have ha' := ha.2
        have hb' := hb.1
        intro he
        linarith
      have hmass := congrArg (fun μ : Measure ℝ => μ {a}) h
      simp [Measure.dirac_apply', hne.symm] at hmass
    · rw [Measure.map_dirac' (f := fun x => y x 1 + c) (hcont.add continuous_const).measurable]
      congr 1
      dsimp [f] at hfa
      linarith
    · rw [Measure.map_dirac' (f := fun x => y x 1 + c) (hcont.add continuous_const).measurable]
      congr 1
      dsimp [f] at hfb
      linarith
