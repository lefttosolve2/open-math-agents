import OMAStatements.S_mo_357810

open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_357810.main := by
  constructor
  · intro N hN t
    constructor
    · rintro ⟨s, hts, hs⟩
      exact Nat.eq_zero_of_le_zero (by simpa [hs] using hN hts)
    · intro ht
      exact ⟨t, le_rfl, ht⟩
  · intro t
    simpa using poissonMeasure_real_singleton t 0