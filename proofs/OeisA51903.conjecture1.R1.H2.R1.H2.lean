import OMAReductions.R_OeisA51903_conjecture1_R1_H2_R1
import Mathlib

-- Step OeisA51903.conjecture1.R1.H2.R1.H2: the reduction file already proves this hypothesis as extension_criterion.


open Nat in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_OeisA51903_conjecture1_R1_H2_R1.H2 := by
  exact OMA.R_OeisA51903_conjecture1_R1_H2_R1.extension_criterion
