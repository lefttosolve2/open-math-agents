import OMAStatements.S_mo_164751
import Mathlib
open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ProbabilityTheory
universe u v
 theorem OMA.solution : type_of% @OMA.S_mo_164751.main := by
  intro Y X _ _ _ _ ν hν μ hμ κ hκ
  constructor
  · simp
  · constructor
    · intro h
      subst μ
      have hm : Measure.map (Prod.fst : Y × X → Y) (ν ⊗ₘ κ) = ν := by
        change (ν ⊗ₘ κ).fst = ν
        simp
      have hp : Measure.map (fun z : Y × X => (z.1,z.2)) (ν ⊗ₘ κ) = ν ⊗ₘ κ := by
        simpa using (Measure.map_id (ν ⊗ₘ κ))
      have hh := (condDistrib_ae_eq_iff_measure_eq_compProd (μ := ν ⊗ₘ κ)
        (X := Prod.fst) (Y := Prod.snd) measurable_snd.aemeasurable κ).2 (by
          rw [hp, hm])
      simpa [hm] using hh
    · rintro ⟨hμν, hk⟩
      have hm : Measure.map (Prod.fst : Y × X → Y) μ = ν := by
        change μ.fst = ν
        exact hμν
      have hk' : (condDistrib (Prod.snd : Y × X → X) Prod.fst μ) =ᵐ[Measure.map Prod.fst μ] κ := by
        rw [hm]
        exact hk
      have hh := (condDistrib_ae_eq_iff_measure_eq_compProd (μ := μ)
        (X := Prod.fst) (Y := Prod.snd) measurable_snd.aemeasurable κ).1 hk'
      have hp : Measure.map (fun z : Y × X => (z.1,z.2)) μ = μ := by
        simpa using (Measure.map_id μ)
      rw [hp] at hh
      rw [hm] at hh
      exact hh.symm
