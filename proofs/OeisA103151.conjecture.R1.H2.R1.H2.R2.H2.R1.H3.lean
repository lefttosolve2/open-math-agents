import OMAReductions.R_OeisA103151_conjecture_R1_H2_R1_H2_R2_H2_R1

-- Credit: @billylubanski
theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R2_H2_R1.H3 := by
  unfold OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R2_H2_R1.H3
  simp_rw [Nat.prime_def_minFac]
  decide +kernel
