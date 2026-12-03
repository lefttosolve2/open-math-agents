import OMAStatements.S_mo_164751

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_164751.main := by
  intro Y X _ _ _ _ ν _ μ _ κ _
  have hproj : (ν ⊗ₘ κ).fst = ν := Measure.fst_compProd _ _
  have hcond : condDistrib (Prod.snd : Y × X → X) Prod.fst μ =ᵐ[μ.fst] κ ↔ μ = μ.fst ⊗ₘ κ := by
    simpa [Measure.fst] using condDistrib_ae_eq_iff_measure_eq_compProd
      (μ := μ) Prod.fst measurable_snd.aemeasurable κ
  refine ⟨hproj, ?_⟩
  constructor
  · intro h
    have hfst : μ.fst = ν := h ▸ hproj
    refine ⟨hfst, ?_⟩
    rw [← hfst]
    exact hcond.mpr (by rw [hfst, h])
  · rintro ⟨hfst, hκ⟩
    rw [← hfst]
    exact (hcond.mp (by rwa [hfst])).symm
