import OMAReductions.R_OeisA166944_conjecture_R2_H2_R2
import Mathlib

/-!
# GALOIS V53 Full-Palette Bridge Proof of `OeisA166944.conjecture.R2.H2.R2.H1`
-/

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_OeisA166944_conjecture_R2_H2_R2.H1 := by
  try unfold OMA.R_OeisA166944_conjecture_R2_H2_R2.H1 at *
  try simp only [OMA.R_OeisA166944_conjecture_R2_H2_R2.H1] at *
  first | rfl | decide +kernel | norm_num
