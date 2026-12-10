import OMAStatements.S_mo_195892

open OMA.S_mo_195892

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_195892.main := by
  intro Ω _ _ μ _ _ V hV
  have hne : V.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hV (h ▸ MeasurableSet.empty)
  obtain ⟨v0, hv0⟩ := hne
  refine ⟨fun v => Set.indicator {(v : Ω)} (fun _ => (1 : ℝ)),
    Set.indicator V (fun _ => (1 : ℝ)), ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    exact measurable_const.indicator (measurableSet_singleton _)
  · intro v x
    by_cases h : x = (v : Ω) <;> simp [Set.indicator, h]
  · intro v
    rw [integral_indicator_const _ (measurableSet_singleton _)]
    simp [Measure.real, measure_singleton]
  · intro x
    by_cases hx : x ∈ V
    · rw [Set.indicator_of_mem hx]
      constructor
      · rintro _ ⟨v, rfl⟩
        by_cases h : x = (v : Ω) <;> simp [Set.indicator, h]
      · intro b hb
        apply hb
        refine ⟨⟨x, hx⟩, ?_⟩
        simp
    · rw [Set.indicator_of_notMem hx]
      have h0 : ∀ v : V, Set.indicator {(v : Ω)} (fun _ => (1 : ℝ)) x = 0 := by
        intro v
        have : x ≠ (v : Ω) := fun h => hx (h ▸ v.2)
        simp [Set.indicator, this]
      constructor
      · rintro _ ⟨v, rfl⟩
        exact le_of_eq (h0 v)
      · intro b hb
        apply hb
        exact ⟨⟨v0, hv0⟩, h0 _⟩
  · have hset : {x | 0 < Set.indicator V (fun _ => (1 : ℝ)) x} = V := by
      ext x
      by_cases hx : x ∈ V <;> simp [Set.indicator, hx]
    constructor
    · intro hZ
      apply hV
      rw [← hset]
      exact measurableSet_lt measurable_const hZ
    · rw [hset]
      exact hV
