import OMAStatements.S_oeis_a212958

open OMA.S_oeis_a212958

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a212958.main) := by
  intro h
  have hc : pairCount 2 = 6 := by decide +kernel
  have he := (h 2 (by decide)).2
  have ht : (2 - 1 : ℕ).totient + 1 = 2 := by decide
  omega
