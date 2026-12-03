import OMAStatements.S_mo_164751
import Mathlib
open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_164751.main := by
  intro Y X _ _ _ _ ν _ μ _ κ _
  have hfst : (ν ⊗ₘ κ).fst = ν := Measure.fst_compProd ν κ
  have hid : (fun x : Y × X => (x.1, x.2)) = id := rfl
  refine ⟨hfst, ?_⟩
  constructor
  · rintro rfl
    refine ⟨hfst, ?_⟩
    have h := condDistrib_ae_eq_of_measure_eq_compProd (μ := ν ⊗ₘ κ) (Y := Prod.snd) Prod.fst
      measurable_snd.aemeasurable (κ := κ) (by
        rw [hid, Measure.map_id]
        change ν ⊗ₘ κ = (ν ⊗ₘ κ).fst ⊗ₘ κ
        rw [hfst])
    change condDistrib Prod.snd Prod.fst (ν ⊗ₘ κ) =ᵐ[(ν ⊗ₘ κ).fst] κ at h
    rwa [hfst] at h
  · rintro ⟨h1, h2⟩
    have h := compProd_map_condDistrib (mβ := inferInstance) (μ := μ) (X := Prod.fst) (Y := Prod.snd)
      measurable_snd.aemeasurable
    rw [hid, Measure.map_id] at h
    rw [← h]
    change ν ⊗ₘ κ = μ.fst ⊗ₘ _
    rw [h1]
    exact (Measure.compProd_congr h2).symm
