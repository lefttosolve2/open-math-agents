import OMAStatements.S_arxiv_2501_01976

theorem OMA.X_arxiv_2501_01976.deriv (α γ t : ℝ) (hγ : 0 < γ) (ht : 0 ≤ t) :
    HasDerivAt (OMA.S_arxiv_2501_01976.cumulative α γ) (OMA.S_arxiv_2501_01976.density α γ t) t := by
  have hu : HasDerivAt (fun s : ℝ => 1 + s / γ) (1 / γ) t := by
    simpa using ((hasDerivAt_id t).div_const γ).const_add 1
  have hpos : 0 < 1 + t / γ := by have : 0 ≤ t / γ := div_nonneg ht hγ.le; linarith
  have hp := hu.rpow_const (p := α) (Or.inl hpos.ne')
  have hpow : 0 < (1 + t / γ) ^ α := Real.rpow_pos_of_pos hpos α
  have hfin := (hp.inv hpow.ne').const_sub 1
  have hfun : OMA.S_arxiv_2501_01976.cumulative α γ = fun y => 1 - ((1 + y / γ) ^ α)⁻¹ := by
    funext y; simp [OMA.S_arxiv_2501_01976.cumulative, one_div]
  rw [hfun]
  refine hfin.congr_deriv ?_
  unfold OMA.S_arxiv_2501_01976.density
  have e1 : (1 + t / γ) ^ (1 + α) = (1 + t / γ) ^ α * (1 + t / γ) := by
    rw [show (1 + α) = α + 1 by ring, Real.rpow_add_one hpos.ne']
  have e2 : (1 + t / γ) ^ (α - 1) * (1 + t / γ) = (1 + t / γ) ^ α := by
    rw [← Real.rpow_add_one hpos.ne']; ring_nf
  rw [e1, ← e2]
  have h3 : 0 < (1 + t / γ) ^ (α - 1) := Real.rpow_pos_of_pos hpos _
  field_simp

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_01976.main := by
  intro α γ hα hα1 hγ
  have hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (OMA.S_arxiv_2501_01976.cumulative α γ)
      (OMA.S_arxiv_2501_01976.density α γ t) t := fun t ht => OMA.X_arxiv_2501_01976.deriv α γ t hγ ht
  have hnn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ OMA.S_arxiv_2501_01976.density α γ t := by
    intro t ht
    unfold OMA.S_arxiv_2501_01976.density
    have : 0 < 1 + t / γ := by have : 0 < t / γ := div_pos ht hγ; linarith
    exact div_nonneg (div_nonneg hα.le hγ.le) (Real.rpow_nonneg this.le _)
  have hlim : Filter.Tendsto (OMA.S_arxiv_2501_01976.cumulative α γ) Filter.atTop (nhds 1) := by
    unfold OMA.S_arxiv_2501_01976.cumulative
    have h1 : Filter.Tendsto (fun t : ℝ => 1 + t / γ) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ _ (Filter.Tendsto.atTop_div_const hγ Filter.tendsto_id)
    have h2 := (tendsto_rpow_atTop hα).comp h1
    have h3 := h2.inv_tendsto_atTop
    have h4 := (tendsto_const_nhds (x := (1 : ℝ))).sub h3
    simpa [Function.comp_def, one_div] using h4
  have h0 : OMA.S_arxiv_2501_01976.cumulative α γ 0 = 0 := by
    simp [OMA.S_arxiv_2501_01976.cumulative]
  refine ⟨h0, fun t ht => hd t (Set.mem_Ici.mpr (le_of_lt ht)), ?_, ?_⟩
  · exact integrableOn_Ioi_deriv_of_nonneg' hd hnn hlim
  · rw [integral_Ioi_of_hasDerivAt_of_nonneg
      (hd 0 Set.self_mem_Ici).continuousAt.continuousWithinAt
      (fun t ht => hd t (Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp ht)))) hnn hlim, h0, sub_zero]
