import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H2_R1
import Mathlib

/-!
The `ncard` of the neighbor set is the cardinality of its finset, which is the fintype
cardinality of the neighbor set, that is, the degree.
-/

theorem OMA.solution :
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H2_R1.H2 := by
  intro V G v _
  rw [← SimpleGraph.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card', Set.toFinset_card]
