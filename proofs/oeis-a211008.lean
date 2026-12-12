import OMAStatements.S_oeis_a211008

-- The posted formal conjecture is reflexive as stated; this does not prove the OEIS claim.
theorem OMA.solution : type_of% @OMA.S_oeis_a211008.main := by
  intro n
  rfl
