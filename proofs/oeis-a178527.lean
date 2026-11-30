import OMAStatements.S_oeis_a178527

open OMA.S_oeis_a178527

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a178527.main) := by
  intro h
  have hd : ¬ (count ordinaryPair (607-4) * count inSequence 607 <
      count sequencePair (607-4) * count Nat.Prime 607) := by decide +kernel
  exact hd (h 607 (by decide))
