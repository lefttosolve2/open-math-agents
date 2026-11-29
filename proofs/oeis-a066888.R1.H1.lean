import OMAReductions.R_oeis_a066888_R1
import Mathlib

set_option maxRecDepth 100000 in
 theorem OMA.solution : OMA.R_oeis_a066888_R1.H1 := by
  intro n hn hpos
  interval_cases n <;>
    norm_num [OMA.R_oeis_a066888_R1.H1, OMA.S_oeis_a066888.a, OMA.S_oeis_a066888.T] <;>
    decide
