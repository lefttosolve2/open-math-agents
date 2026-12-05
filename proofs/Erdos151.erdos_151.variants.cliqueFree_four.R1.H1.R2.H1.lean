import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2
import Mathlib

-- Step Erdos151.erdos_151.variants.cliqueFree_four.R1.H1.R2.H1: the reduction file already proves this hypothesis as rank_minimal.


open Nat in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2.H1 := by
  exact OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2.rank_minimal
