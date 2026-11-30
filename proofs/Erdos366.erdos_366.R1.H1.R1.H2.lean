import OMAReductions.R_Erdos366_erdos_366_R1_H1_R1
import Mathlib

/-!
Since `n` and `n + 1 = b q ^ 2` are coprime, `n * (b q)` is squarefull exactly when both `n` and
`b q` are; and for squarefree `b`, `b q` is squarefull exactly when `b q ^ 2` is cubefull
(compare valuations prime by prime). The reduction file already records this argument as
`twist_endpoint_reconstruction`.
-/

theorem OMA.solution : OMA.R_Erdos366_erdos_366_R1_H1_R1.H2 :=
  OMA.R_Erdos366_erdos_366_R1_H1_R1.twist_endpoint_reconstruction
