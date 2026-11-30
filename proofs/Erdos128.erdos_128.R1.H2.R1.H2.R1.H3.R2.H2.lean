import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2
import Mathlib

/-!
The transfer between the two counts: the neighbor set of `v` is the coercion of the universal
finset filtered by adjacency to `v`, so its `ncard` is the filter cardinality.
-/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2.H2 := by
  intro V _ _ G _ v
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp
