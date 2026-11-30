import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H1_R1_H2_R1
import Mathlib

/-!
The hypotheses include both the absence of a proper colouring of `L` and, as the last premise,
the existence of one; these contradict each other directly, for every `n`.
-/

theorem OMA.solution : OMA.R_Erdos19_erdos_19_variants_large_n_R1_H1_R1_H2_R1.H2 := by
  intro R
  refine Filter.Eventually.of_forall ?_
  intro n K L h1 h2 h3 h4 hno h6 h7 h8 h9 h10 hc
  exact hno hc
