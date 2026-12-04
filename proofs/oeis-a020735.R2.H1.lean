import OMAReductions.R_oeis_a020735_R2
import Mathlib

-- Adapted from the merged proof of oeis-a020735.R1.H1 (PR #42031 by @prathameshnium): same argument with the constants changed.
-- The finite check for 5 ≤ n ≤ 10004 is already established in the reduction file as `Tab.finite_part`.

theorem OMA.solution : OMA.R_oeis_a020735_R2.H1 := OMA.R_oeis_a020735_R2.Tab.finite_part
