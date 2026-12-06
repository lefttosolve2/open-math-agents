import OMAStatements.S_oeis_a396354

/-! The stated formula is the defining equation of `a`, so each instance is
definitional equality. -/

theorem OMA.solution : type_of% @OMA.S_oeis_a396354.main := fun _ _ => rfl
