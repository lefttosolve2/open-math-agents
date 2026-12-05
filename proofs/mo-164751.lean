import OMAStatements.S_mo_164751

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_164751.main := by
  intro Y X _ _ _ _ ν _ μ _ κ _
  refine ⟨Measure.fst_compProd ν κ, ?_⟩
  have h : (condDistrib (Prod.snd : Y × X → X) Prod.fst μ =ᵐ[μ.fst] κ) ↔
      μ = μ.fst ⊗ₘ κ := by
    simpa [Measure.fst] using
      (condDistrib_ae_eq_iff_measure_eq_compProd (μ := μ)
        (Prod.fst : Y × X → Y) measurable_snd.aemeasurable κ)
  constructor
  · intro he
    have hf : μ.fst = ν := by rw [← he, Measure.fst_compProd]
    refine ⟨hf, ?_⟩
    rw [← hf]
    apply h.mpr
    rw [hf, he]
  · rintro ⟨hf, hk⟩
    rw [← hf] at hk ⊢
    exact (h.mp hk).symm
