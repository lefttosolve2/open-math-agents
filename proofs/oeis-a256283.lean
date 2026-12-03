import OMAStatements.S_oeis_a256283

open OMA.S_oeis_a256283

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a256283.main) := by
  rintro ⟨first, _, hf⟩
  have h : term 193 = term 342 := by decide
  have h' := congrArg first h
  rw [hf, hf] at h'
  omega
