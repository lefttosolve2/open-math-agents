import OMAReductions.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H2_R1

-- Step Erdos835.johnson_chromaticNumber.R2.H1.R1.H1.R1.H2.R1.H2
/-! This is the theorem `two_point_iff` proved in the parent reduction `Erdos835.johnson_chromaticNumber.R2.H1.R1.H1.R1`. -/

theorem OMA.solution : OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro k hk hodd
  exact OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1.two_point_iff hk hodd
