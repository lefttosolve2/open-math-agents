import OMAStatements.S_arxiv_2003_13632

-- Problem: arxiv-2003.13632
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13632.main := by
  have hexp : Filter.Tendsto (fun t : ℝ => t⁻¹ * (Real.exp t - 1)) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have h := (Real.hasDerivAt_exp 0).tendsto_slope_zero
    simpa using h
  have hatan : Filter.Tendsto (fun t : ℝ => t⁻¹ * Real.arctan t) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have h := (Real.hasDerivAt_arctan 0).tendsto_slope_zero
    simpa using h
  have hmono : nhdsWithin (0:ℝ) (Set.Ioi 0) ≤ nhdsWithin 0 {0}ᶜ := nhdsWithin_mono 0 (fun x hx => ne_of_gt (Set.mem_Ioi.mp hx))
  have hv : Filter.Tendsto (fun c : ℝ => Real.sqrt (c⁻¹ * (Real.exp c - 1))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp (hexp.mono_left hmono)
    rw [Real.sqrt_one] at h
    exact h
  have hu0 : Filter.Tendsto (fun c : ℝ => Real.sqrt (Real.exp c - 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : Continuous (fun c : ℝ => Real.sqrt (Real.exp c - 1)) := Real.continuous_sqrt.comp (Real.continuous_exp.sub continuous_const)
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h
  have hgt : ∀ c : ℝ, 0 < c → 0 < Real.exp c - 1 := by
    intro c hc
    have := Real.add_one_lt_exp (ne_of_gt hc)
    linarith
  have hupos : ∀ c : ℝ, 0 < c → 0 < Real.sqrt (Real.exp c - 1) := fun c hc => Real.sqrt_pos.mpr (hgt c hc)
  have hu : Filter.Tendsto (fun c : ℝ => Real.sqrt (Real.exp c - 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hu0, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact ne_of_gt (hupos c hc)
  have hA := hatan.comp hu
  have hev : ∀ c : ℝ, 0 < c → Real.sqrt (Real.exp c - 1) / Real.sqrt c = Real.sqrt (c⁻¹ * (Real.exp c - 1)) := by
    intro c hc
    rw [inv_mul_eq_div, Real.sqrt_div (le_of_lt (hgt c hc))]
  constructor
  · have h := hA.mul hv
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hc' : 0 < c := hc
    have h1 := hupos c hc'
    have h2 : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc'
    show (Real.sqrt (Real.exp c - 1))⁻¹ * Real.arctan (Real.sqrt (Real.exp c - 1)) * Real.sqrt (c⁻¹ * (Real.exp c - 1)) = OMA.S_arxiv_2003_13632.baseAngle c / (2 * Real.sqrt c)
    rw [← hev c hc']
    simp only [OMA.S_arxiv_2003_13632.baseAngle]
    field_simp
  · have hs : Filter.Tendsto (fun c : ℝ => Real.sqrt (Real.exp c)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hc : Continuous (fun c : ℝ => Real.sqrt (Real.exp c)) := Real.continuous_sqrt.comp Real.continuous_exp
      have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using h
    have h := hv.mul (hu0.add hs)
    rw [zero_add, one_mul] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hc' : 0 < c := hc
    have h2 : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc'
    show Real.sqrt (c⁻¹ * (Real.exp c - 1)) * (Real.sqrt (Real.exp c - 1) + Real.sqrt (Real.exp c)) = OMA.S_arxiv_2003_13632.slitLength c / (2 * Real.sqrt c)
    rw [← hev c hc']
    simp only [OMA.S_arxiv_2003_13632.slitLength]
    field_simp
