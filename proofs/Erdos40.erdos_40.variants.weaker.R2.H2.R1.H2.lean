import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R2_H2_R1
import Mathlib

/-!
# Filter cardinality and set cardinality on an interval

The explicit `id` and `@Finset.filter` application in the statement is
definitionally the filter `(Finset.Icc 1 N).filter (· ∈ A)`, whose cardinality
is the `Set.ncard` of `A ∩ Icc 1 N`.
-/

theorem OMA.solution :
    OMA.R_Erdos40_erdos_40_variants_weaker_R2_H2_R1.H2 := by
  intro A N
  classical
  change ((Finset.Icc 1 N).filter (fun n => n ∈ A)).card = (A ∩ Set.Icc 1 N).ncard
  rw [← Set.ncard_coe_finset ((Finset.Icc 1 N).filter (fun n => n ∈ A))]
  congr 1
  ext x
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_inter_iff, Set.mem_Icc]
  tauto
