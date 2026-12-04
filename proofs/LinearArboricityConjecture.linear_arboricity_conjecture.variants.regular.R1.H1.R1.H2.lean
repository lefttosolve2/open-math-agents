import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1

-- Step LinearArboricityConjecture.linear_arboricity_conjecture.variants.regular.R1.H1.R1.H2: hypothesis H2 of reduction LinearArboricityConjecture.linear_arboricity_conjecture.variants.regular.R1.H1.R1

/-! RESEARCH ATTEMPT (local). Bookkeeping bridge: ncard of a finite set is Nat.card of its subtype, which is the Fintype card, which equals the degree by SimpleGraph.card_neighborSet_eq_degree. -/

theorem OMA.solution : OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H1_R1.H2 := by
  intro V G v _
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
