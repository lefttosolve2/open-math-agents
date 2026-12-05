import OMAReductions.R_Erdos647_erdos_647_variants_infinite_R2
import Mathlib

-- Step Erdos647.erdos_647.variants.infinite.R2.H2: the reduction file already proves this hypothesis as cofactor_classification.


open Nat in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_infinite_R2.H2 := by
  exact OMA.R_Erdos647_erdos_647_variants_infinite_R2.cofactor_classification
