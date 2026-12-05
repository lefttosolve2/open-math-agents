import OMAReductions.R_Erdos695_erdos_695_variants_upperBound_R2
import Mathlib

-- Step Erdos695.erdos_695.variants.upperBound.R2.H2: the reduction file already proves this hypothesis as dyadicInterpolation.


open Nat in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos695_erdos_695_variants_upperBound_R2.H2 := by
  exact OMA.R_Erdos695_erdos_695_variants_upperBound_R2.dyadicInterpolation
