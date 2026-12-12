import OMAReductions.R_Erdos786_erdos_786_parts_ii_R1_H2_R1
import Mathlib

-- The empty set already works: its only subsets are empty, so the cardinalities agree.
theorem OMA.solution : OMA.R_Erdos786_erdos_786_parts_ii_R1_H2_R1.H1 := fun _ =>
  ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), fun a b ha hb _ _ => by
    rw [Finset.subset_empty.mp ha, Finset.subset_empty.mp hb]⟩
