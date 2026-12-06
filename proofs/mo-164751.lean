import OMAStatements.S_mo_164751
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_164751.main := by
  intro Y X _ _ _ _ ν _ μ _ κ _
  constructor
  · exact Measure.fst_compProd ν κ
  · constructor
    · intro h
      have hfst : μ.fst = ν := by
        rw [← h]
        exact Measure.fst_compProd ν κ
      refine ⟨hfst, ?_⟩
      have hcond := (ProbabilityTheory.condDistrib_ae_eq_iff_measure_eq_compProd (μ := μ)
        (Prod.fst : Y × X → Y) measurable_snd.aemeasurable κ).mpr
      have hmap : μ.map (fun p : Y × X => (p.1, p.2)) = μ := Measure.map_id
      have hfst_eq : μ.map Prod.fst = ν := hfst
      rw [hmap, hfst_eq] at hcond
      exact hcond h.symm
    · rintro ⟨hfst, hcond⟩
      have hiff := (ProbabilityTheory.condDistrib_ae_eq_iff_measure_eq_compProd (μ := μ)
        (Prod.fst : Y × X → Y) measurable_snd.aemeasurable κ).mp
      have hmap : μ.map (fun p : Y × X => (p.1, p.2)) = μ := Measure.map_id
      have hfst_eq : μ.map Prod.fst = ν := hfst
      rw [hmap, hfst_eq] at hiff
      exact (hiff hcond).symm
