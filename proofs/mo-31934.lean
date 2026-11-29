import OMAStatements.S_mo_31934

open OMA.S_mo_31934 Set Filter Topology Metric
theorem OMA.solution : type_of% @OMA.S_mo_31934.main := by
  classical
  intro A S
  constructor
  · rintro ⟨v, _, _, hv, hrest, hacc, htravel⟩
    refine ⟨(norm_nonneg _).trans (hacc 0), ?_⟩
    intro p hp q hq
    by_contra hpq
    obtain ⟨T,γ,hT,h0,h1,hcont,hder,_⟩ := htravel p hp q hq hpq
    obtain ⟨k,hk⟩ := Asymptotics.isBigO_iff.mp (hv p).isBigO_sub
    simp only [hrest p hp, sub_zero] at hk
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hk
    obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (hv.continuous.norm.comp_continuousOn hcont)
    let K := max k (max M 0 / ε)
    have hbound (t : ℝ) (ht : t ∈ Ico 0 T) : ‖v (γ t)‖ ≤ K * ‖γ t - p‖ := by
      have hd := norm_nonneg (γ t - p)
      by_cases h : ‖γ t - p‖ < ε
      · exact (hball (by simpa [Metric.mem_ball,dist_eq_norm] using h)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hd)
      · have hle : ‖v (γ t)‖ ≤ M := hM (mem_image_of_mem _ (Ico_subset_Icc_self ht))
        have hdiv := div_nonneg (le_max_right M 0) hε.le
        calc ‖v (γ t)‖ ≤ max M 0 := hle.trans (le_max_left _ _)
             _ = (max M 0 / ε) * ε := (div_mul_cancel₀ _ hε.ne').symm
             _ ≤ (max M 0 / ε) * ‖γ t - p‖ := mul_le_mul_of_nonneg_left (le_of_not_gt h) hdiv
             _ ≤ K * ‖γ t - p‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) hd
    let speed (t : ℝ) : ℂ := if HasDerivWithinAt γ 0 (Ici t) t then 0 else v (γ t)
    have speed_derivative (t : ℝ) (ht : t ∈ Ico 0 T) :
        HasDerivWithinAt γ (speed t) (Ici t) t := by
      by_cases h : HasDerivWithinAt γ 0 (Ici t) t
      · simpa [speed, h] using h
      · simpa [speed, h] using (hder t ht).resolve_left h
    have speed_bound (t : ℝ) (ht : t ∈ Ico 0 T) :
        ‖speed t‖ ≤ K * ‖γ t - p‖ := by
      by_cases h : HasDerivWithinAt γ 0 (Ici t) t
      · simpa [speed, h] using (norm_nonneg _).trans (hbound t ht)
      · simpa [speed, h] using hbound t ht
    have he := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f := fun t => γ t - p) (f' := speed) (K := K)
      (hcont.sub continuousOn_const)
      (fun t ht => (speed_derivative t ht).sub_const p)
      (by simp [h0]) speed_bound T (right_mem_Icc.mpr hT.le)
    exact hpq (sub_eq_zero.mp (by simpa only [h1] using he)).symm
  · rintro ⟨hA,hS⟩
    refine ⟨fun _ => 0,hS.countable,?_,differentiable_const _,by simp,?_,?_⟩
    · intro p hp q hq hne
      exact (hne (hS hp hq)).elim
    · simpa using hA
    · intro p hp q hq hne
      exact (hne (hS hp hq)).elim
