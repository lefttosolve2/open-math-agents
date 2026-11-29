import OMAStatements.S_oeis_a354793

open OMA.S_oeis_a354793

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a354793.main) := by
  intro h
  have hactual : weight 283 = 3 := by decide
  have hexpected := h.1 283 (by decide)
  have hrhs : (encodedBlocks 22 0 21)[2]?.getD 0 = 2 := by decide
  change weight 283 = (encodedBlocks 22 0 21)[2]?.getD 0 at hexpected
  omega
