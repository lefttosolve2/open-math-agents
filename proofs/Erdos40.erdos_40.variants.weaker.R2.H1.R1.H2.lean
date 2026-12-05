import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R2_H1_R1
import Mathlib

/-!
# Filter count and set cardinality on an interval

The filter `(Finset.Icc 1 N).filter (· ∈ B)` is the finset of the elements of
`B ∩ Icc 1 N`, so its cardinality is the `Set.ncard` of that intersection.
-/

theorem OMA.solution :
    OMA.R_Erdos40_erdos_40_variants_weaker_R2_H1_R1.H2 := by
  intro B N
  classical
  rw [← Set.ncard_coe_finset ((Finset.Icc 1 N).filter (fun n => n ∈ B))]
  congr 1
  ext x
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_inter_iff, Set.mem_Icc]
  tauto
