import OMAStatements.S_mo_373119
open MeasureTheory Filter

theorem OMA.solution : type_of% @OMA.S_mo_373119.main := by
  intro X S Ω E _ _ _ _ _ T _ _ μ ν P π U α I hπ he hα β hβ
  have hn (s : S) : ‖β s‖ = ‖α (π s)‖ :=
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ _
  have hi : MemLp β 2 μ := by
    refine (hα.comp_measurePreserving hπ).congr_norm hβ (Eventually.of_forall ?_)
    intro s
    rw [hn, Function.comp_apply, Real.norm_of_nonneg (norm_nonneg _)]
  refine ⟨hi, ?_⟩
  rw [he _ hi]
  have hm : AEStronglyMeasurable (fun x => ‖α x‖ ^ 2) (μ.map π) := by
    rw [hπ.map_eq]
    exact hα.aestronglyMeasurable.pow 2
  rw [← hπ.map_eq, integral_map hπ.aemeasurable hm]
  exact integral_congr_ae (Eventually.of_forall (fun s => congrArg (fun z : ℝ => z ^ 2) (hn s)))
