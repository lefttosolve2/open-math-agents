import OMAStatements.S_oeis_a213340
-- OEIS A213340, formalized by @Ciphore.
open OMA.S_oeis_a213340
theorem OMA.solution : type_of% @OMA.S_oeis_a213340.main := by
  intro k t
  unfold esValue middleFactor
  refine ⟨by positivity, by positivity, ?_⟩
  push_cast
  field_simp <;> ring
