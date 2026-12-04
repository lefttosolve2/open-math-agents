import OMAStatements.S_mo_419275

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.X_mo_419275

theorem natural_zero_eq_bot {Ω : Type*} [m : MeasurableSpace Ω] (t : ℝ≥0) :
    (Filtration.natural (m := m) (OMA.S_mo_419275.zeroProcess Ω)
      (fun _ => stronglyMeasurable_const)) t = ⊥ := by
  apply le_antisymm _ bot_le
  refine iSup₂_le fun j _ => ?_
  exact (MeasurableSpace.comap_const (α := Ω) (0 : ℝ)).le

end OMA.X_mo_419275

theorem OMA.solution : type_of% @OMA.S_mo_419275.main := by
  intro Ω _ P _ F W hW _ _
  refine ⟨fun t => stronglyMeasurable_const, fun t ω => rfl, ?_⟩
  intro hA
  have h1 := hA 1
  rw [OMA.X_mo_419275.natural_zero_eq_bot] at h1
  obtain ⟨c, hc⟩ := stronglyMeasurable_bot_iff.mp h1
  have hlaw := hW.hasLaw_eval 1
  have hne : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have := nullSingletonClass_gaussianReal (μ := 0) hne
  have hmap := hlaw.map_eq
  rw [hc, Measure.map_const] at hmap
  have := congrArg (fun μ : Measure ℝ => μ {c}) hmap
  simp at this
