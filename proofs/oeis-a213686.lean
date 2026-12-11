import OMAStatements.S_oeis_a213686

open OMA.S_oeis_a213686 in
theorem OMA.solution : type_of% @OMA.S_oeis_a213686.main := by
  intro k t
  refine ⟨by unfold esValue; omega, by unfold firstDenominator; omega, ?_⟩
  simp only [esValue, firstDenominator, factorB, factorC]
  push_cast
  field_simp
  ring
