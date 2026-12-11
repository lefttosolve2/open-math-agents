import OMAReductions.R_oeis_a123689_R1
import Mathlib
namespace OMA.R_oeis_a123689_R1_H3_R1

open OMA.S_oeis_a123689
def H1 : Prop := a 31 = 740
def H2 : Prop := a 32 = 794 ∧ a 33 = 846 ∧ a 34 = 894 ∧ a 35 = 952
theorem main : H1 → H2 → OMA.R_oeis_a123689_R1.H3 := by
  intro h1 h2
  exact ⟨h1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩
end OMA.R_oeis_a123689_R1_H3_R1
