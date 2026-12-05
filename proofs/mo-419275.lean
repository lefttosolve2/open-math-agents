import OMAStatements.S_mo_419275

open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_419275.main := by
  intro Ω _ P _ F W hW _ _
  refine ⟨fun _ => stronglyMeasurable_const, fun _ _ => rfl, ?_⟩
  intro hA
  have key : ∀ m : MeasurableSpace Ω, m = ⊥ → StronglyMeasurable[m] (W 1) → False := by
    rintro m rfl h1
    obtain ⟨c, hc⟩ := (stronglyMeasurable_bot_iff).1 h1
    have hmap := (hW.hasLaw_eval 1).map_eq
    rw [hc, Measure.map_const] at hmap
    have hac := gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero
    have h0 : gaussianReal 0 1 {c} = 0 := hac (Real.volume_singleton)
    rw [← hmap] at h0
    simp at h0
  refine key _ ?_ (hA 1)
  exact (Filtration.natural_eq_comap _ _ 1).trans (MeasurableSpace.comap_const (fun _ => (0:ℝ)))
