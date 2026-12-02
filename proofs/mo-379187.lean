import OMAStatements.S_mo_379187

-- Credit: @yuanchen19940503
open Set MeasureTheory Filter

private theorem mo379187_memLp :
    MemLp (fun t : ℝ => ((if 1 < t then 1 else 0 : ℝ), (0 : ℝ))) ⊤
      (volume.restrict (Set.Ioo (0 : ℝ) 2)) := by
  have hfun :
      (fun t : ℝ => ((if 1 < t then 1 else 0 : ℝ), (0 : ℝ))) =
        (Set.Ioi (1 : ℝ)).indicator (fun _ : ℝ => ((1 : ℝ), (0 : ℝ))) := by
    funext t
    by_cases h : 1 < t <;> simp [Set.indicator, Set.mem_Ioi, h]
  rw [hfun]
  apply MemLp.indicator
  all_goals first
    | exact measurableSet_Ioi
    | exact measurableSet_Ioi.nullMeasurableSet
    | exact memLp_top_const _

private theorem mo379187_no_continuous_step (f : ℝ → ℝ)
    (hf : ContinuousOn f (Ioo 0 2)) :
    ¬ (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 2), f t = (if 1 < t then 1 else 0 : ℝ)) := by
  intro h
  have hL : Ioc (0 : ℝ) 1 ⊆ Ioo 0 2 := fun _ ht =>
    ⟨ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩
  have hR : Ico (1 : ℝ) 2 ⊆ Ioo 0 2 := fun _ ht =>
    ⟨lt_of_lt_of_le (by norm_num) ht.1, ht.2⟩
  have left : f =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun _ => 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hL h,
      ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))] with t ht hm
    simpa [if_neg (not_lt.mpr hm.2)] using ht
  have right : f =ᵐ[volume.restrict (Ico (1 : ℝ) 2)] fun _ => 1 := by
    have hne : ∀ᵐ t ∂volume.restrict (Ico (1 : ℝ) 2), t ≠ 1 := by
      rw [ae_iff]
      simp
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hR h,
      ae_restrict_mem (μ := volume) (measurableSet_Ico (a := (1 : ℝ)) (b := 2)), hne]
      with t ht hm hn
    simpa [if_pos (lt_of_le_of_ne hm.1 hn.symm)] using ht
  have h0 : f 1 = 0 :=
    Measure.eqOn_Ioc_of_ae_eq volume left (hf.mono hL) continuousOn_const
      (show (1 : ℝ) ∈ Ioc 0 1 by norm_num)
  have h1 : f 1 = 1 :=
    Measure.eqOn_Ico_of_ae_eq volume right (hf.mono hR) continuousOn_const
      (show (1 : ℝ) ∈ Ico 1 2 by norm_num)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_379187.main := by
  refine ⟨fun t => ((if 1 < t then 1 else 0 : ℝ), (0 : ℝ)), mo379187_memLp, ?_, ?_⟩
  · intro t ht
    simp [not_lt.mpr ht.2]
  · rintro ⟨u, hu, htrace⟩
    apply mo379187_no_continuous_step (fun t => (u t).1) (continuous_fst.comp_continuousOn hu)
    filter_upwards [htrace] with t ht
    simpa [OMA.S_mo_379187.trace, OMA.S_mo_379187.representative] using congrArg Prod.fst ht
