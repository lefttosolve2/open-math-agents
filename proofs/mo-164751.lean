import OMAStatements.S_mo_164751
import Mathlib

/-!
The first marginal of ν ⊗ₘ κ is ν. If ν ⊗ₘ κ = μ, uniqueness of the disintegration gives
condDistrib snd fst μ =ᵐ[ν] κ. Conversely μ = μ.fst ⊗ₘ condDistrib snd fst μ, and the
a.e.-equal kernel κ gives the same composition product.
-/

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_164751.main := by
  intro Y X _ _ _ _ ν _ μ _ κ _
  have hfst : (ν ⊗ₘ κ).fst = ν := Measure.fst_compProd ν κ
  refine ⟨hfst, ⟨?_, ?_⟩⟩
  · rintro rfl
    refine ⟨hfst, ?_⟩
    have := condDistrib_ae_eq_of_measure_eq_compProd (μ := ν ⊗ₘ κ) (Y := Prod.snd) Prod.fst
      measurable_snd.aemeasurable (κ := κ) ?_
    · change condDistrib _ _ _ =ᵐ[(ν ⊗ₘ κ).fst] κ at this
      rwa [hfst] at this
    · change (ν ⊗ₘ κ).map (fun x => (x.1, x.2)) = (ν ⊗ₘ κ).fst ⊗ₘ κ
      simp only [Prod.mk.eta, Measure.map_id', hfst]
  · rintro ⟨h1, h2⟩
    rw [Measure.compProd_congr h2.symm, ← h1]
    have := compProd_map_condDistrib (μ := μ) (X := Prod.fst) (Y := Prod.snd) (mβ := inferInstance)
      measurable_snd.aemeasurable
    simp only [Prod.mk.eta, Measure.map_id'] at this
    exact this
