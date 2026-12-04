import OMAStatements.S_arxiv_2501_01976

namespace OMA.P_arxiv_2501_01976

open OMA.S_arxiv_2501_01976 MeasureTheory Filter Set
open scoped Topology

theorem solution : type_of% @OMA.S_arxiv_2501_01976.main := by
  intro α γ hα _ hγ
  have hcum0 : cumulative α γ 0 = 0 := by
    simp [cumulative]
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (cumulative α γ) (density α γ t) t := by
    intro t ht
    have hpos : 0 < 1 + t / γ := by
      have : 0 ≤ t / γ := div_nonneg ht hγ.le
      linarith
    have hu : HasDerivAt (fun s : ℝ => 1 + s / γ) (1 / γ) t := by
      simpa using ((hasDerivAt_id t).div_const γ).const_add 1
    have hrpow := hu.rpow_const (p := -α) (Or.inl hpos.ne')
    have h1 := (hasDerivAt_const t (1 : ℝ)).sub hrpow
    have heq : (fun s : ℝ => 1 - (1 + s / γ) ^ (-α)) =ᶠ[𝓝 t] cumulative α γ := by
      have hopen : {s : ℝ | 0 < 1 + s / γ} ∈ 𝓝 t :=
        (isOpen_lt continuous_const (continuous_const.add (continuous_id.div_const γ))).mem_nhds hpos
      filter_upwards [hopen] with s hs
      unfold cumulative
      rw [Real.rpow_neg hs.le, one_div]
    refine (h1.congr_of_eventuallyEq heq.symm).congr_deriv ?_
    unfold density
    have hexp : -α - 1 = -(1 + α) := by ring
    rw [hexp, Real.rpow_neg hpos.le]
    ring
  have hnonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ density α γ t := by
    intro t ht
    unfold density
    have hpos : 0 < 1 + t / γ := by
      have : 0 < t / γ := div_pos ht hγ
      linarith
    exact div_nonneg (div_nonneg hα.le hγ.le) (Real.rpow_nonneg hpos.le _)
  have htend : Tendsto (cumulative α γ) atTop (𝓝 1) := by
    have hlin : Tendsto (fun t : ℝ => 1 + t / γ) atTop atTop := by
      have h1 : Tendsto (fun t : ℝ => t / γ) atTop atTop :=
        tendsto_id.atTop_div_const hγ
      simpa using tendsto_const_nhds.add_atTop h1
    have hpow : Tendsto (fun t : ℝ => (1 + t / γ) ^ α) atTop atTop :=
      (tendsto_rpow_atTop hα).comp hlin
    have hinv : Tendsto (fun t : ℝ => 1 / (1 + t / γ) ^ α) atTop (𝓝 0) := by
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp hpow
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    rw [sub_zero] at hsub
    exact hsub
  refine ⟨hcum0, fun t ht => hderiv t ht.le, ?_, ?_⟩
  · exact integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend
  · rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend, hcum0, sub_zero]

end OMA.P_arxiv_2501_01976

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_01976.main :=
  OMA.P_arxiv_2501_01976.solution
