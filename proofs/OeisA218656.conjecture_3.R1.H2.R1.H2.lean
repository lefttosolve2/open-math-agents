import OMAReductions.R_OeisA218656_conjecture_3_R1_H2_R1

-- Step OeisA218656.conjecture_3.R1.H2.R1.H2
/-! This is the theorem `prime_iff_threshold` proved in the parent reduction `OeisA218656.conjecture_3.R1`. -/

theorem OMA.solution : OMA.R_OeisA218656_conjecture_3_R1_H2_R1.H2 := by
  intro n x hx hxn
  exact OMA.R_OeisA218656_conjecture_3_R1.prime_iff_threshold n x hx hxn
