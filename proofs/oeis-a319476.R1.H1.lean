import OMAReductions.R_oeis_a319476_R1

namespace OMA.P_oeis_a319476_R1_H1

open OMA.S_oeis_a319476

theorem case_one : a (1 ^ 2) = b (1 - 1) - 1 := by
  decide +kernel

theorem case_two : a (2 ^ 2) = b (2 - 1) - 1 := by
  decide +kernel

end OMA.P_oeis_a319476_R1_H1

theorem OMA.solution : OMA.R_oeis_a319476_R1.H1 := by
  intro n h1 h2
  have h : n = 1 ∨ n = 2 := by omega
  rcases h with rfl | rfl
  · exact OMA.P_oeis_a319476_R1_H1.case_one
  · exact OMA.P_oeis_a319476_R1_H1.case_two
