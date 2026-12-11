import OMAReductions.R_oeis_a123689_R1
import Mathlib
namespace OMA.R_oeis_a123689_R1_H4_R1

open OMA.S_oeis_a123689
def H1 : Prop := a 36 = 1006
def H2 : Prop := a 37 = 1060 ∧ a 38 = 1124 ∧ a 39 = 1184 ∧ a 40 = 1248
theorem main : H1 → H2 → OMA.R_oeis_a123689_R1.H4 := by
  intro h1 h2
  exact ⟨h1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩
end OMA.R_oeis_a123689_R1_H4_R1
