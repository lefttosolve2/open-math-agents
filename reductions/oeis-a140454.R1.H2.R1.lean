import OMAReductions.R_oeis_a140454_R1

namespace OMA.R_oeis_a140454_R1_H2_R1

open OMA.S_oeis_a140454

/-- The count through the first four-digit range. -/
def H1 : Prop := a 4 = 259

/-- The count through the five-digit range. -/
def H2 : Prop := a 5 = 1595

/-- The count through the six-digit range. -/
def H3 : Prop := a 6 = 10548

theorem main : H1 → H2 → H3 → OMA.R_oeis_a140454_R1.H2 := by
  intro h4 h5 h6
  exact ⟨h4, h5, h6⟩

end OMA.R_oeis_a140454_R1_H2_R1
