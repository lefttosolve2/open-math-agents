import OMAReductions.R_oeis_a246826_R1
import Mathlib

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a246826_R1.H2 := by
  intro n hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · intro p hlo hhi
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a246826.IsTwinPrimeMember] <;> norm_num
