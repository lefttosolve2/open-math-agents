import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R2_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R2.H1.R1.H3: a unitary perfect number is positive and satisfies the
-- product formula. Both facts are already in the import chain: positivity is part of the definition, and the product
-- formula is `Graham1052.prod_eq_two_mul` of the merged reduction Erdos1052.erdos_1052.R2.H2.R1.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R2_H1_R1.H3 :=
  fun _ h => ⟨h.2, OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052.prod_eq_two_mul h⟩
