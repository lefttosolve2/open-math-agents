import OMAReductions.R_oeis_a240130_R1_H2_R1
import Mathlib

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a240130_R1_H2_R1.H1 := by
  intro p h1 h2 x0
  interval_cases p <;> norm_num at x0 <;> first
    | (use 4; norm_num; done)
    | (use 2; norm_num; done)
    | (use 10; norm_num; done)
    | (use 6; norm_num; done)
    | (use 8; norm_num; done)
    | (use 14; norm_num; done)
    | (use 20; norm_num; done)
    | (use 18; norm_num; done)
    | (use 12; norm_num; done)
    | (use 26; norm_num; done)
    | (use 16; norm_num; done)
    | (use 22; norm_num; done)
    | (use 24; norm_num; done)
    | (use 28; norm_num; done)
    | (use 30; norm_num; done)
    | (use 32; norm_num; done)
    | (use 36; norm_num; done)
    | (use 38; norm_num; done)
    | (use 40; norm_num; done)
    | (use 44; norm_num; done)
    | (use 58; norm_num; done)
