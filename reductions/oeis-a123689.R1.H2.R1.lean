import OMAReductions.R_oeis_a123689_R1
import Mathlib
namespace OMA.R_oeis_a123689_R1_H2_R1

open OMA.S_oeis_a123689
def H1 : Prop := a 26 = 522
def H2 : Prop := a 27 = 560 ∧ a 28 = 608 ∧ a 29 = 648 ∧ a 30 = 698
theorem main : H1 → H2 → OMA.R_oeis_a123689_R1.H2 := by
  intro h1 h2
  exact ⟨h1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩
end OMA.R_oeis_a123689_R1_H2_R1
