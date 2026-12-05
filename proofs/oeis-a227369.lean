import OMAStatements.S_oeis_a227369

open OMA.S_oeis_a227369

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a227369.main) := by
  intro h
  exact (by decide : newPosition 3 ≠ newSum (leastCode 3)) (h 3)
