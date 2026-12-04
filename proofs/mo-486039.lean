import OMAStatements.S_mo_486039
open OMA.S_mo_486039
open Set MeasureTheory ProbabilityTheory TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_486039.main := by
  classical
  intro H E _ _ _ _ _ _ _ _ _ _ _ _ _ i hi μ hμ
  obtain ⟨S, hS, hDense⟩ := exists_countable_dense H
  refine ⟨S, hS, hS.measurableSet, ?_, ?_⟩
  · intro ν hGaussian hVariance
    obtain ⟨z, hz⟩ := exists_ne (0 : H)
    let L : StrongDual ℝ H := innerSL ℝ z
    have hL : L ≠ 0 := by
      intro h
      apply hz
      have hh := DFunLike.congr_fun h z
      simpa [L, inner_self_eq_zero] using hh
    have hv : (variance L ν).toNNReal ≠ 0 :=
      ne_of_gt (Real.toNNReal_pos.mpr (hVariance L hL))
    apply (measure_null_iff_singleton hS).mpr
    intro x _
    apply le_antisymm _ bot_le
    calc
      ν {x} ≤ ν (L ⁻¹' {L x}) := measure_mono (singleton_subset_iff.mpr (by simp))
      _ = (ν.map L) {L x} :=
        (Measure.map_apply L.continuous.measurable (measurableSet_singleton _)).symm
      _ = 0 := by
        rw [IsGaussian.map_eq_gaussianReal L]
        exact gaussianReal_absolutelyContinuous _ hv (measure_singleton _)
  · have h : i '' closure S ⊆ closure (i '' S) := by
      first
      | exact image_closure_subset_closure_image i.continuous
      | exact i.continuous.image_closure_subset
      | exact?
    rw [hDense.closure_eq, image_univ] at h
    have h' := closure_minimal h isClosed_closure
    rw [hi.closure_eq] at h'
    rw [univ_subset_iff.mp h', measure_univ]
