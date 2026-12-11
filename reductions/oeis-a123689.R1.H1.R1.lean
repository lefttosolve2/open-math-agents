import OMAReductions.R_oeis_a123689_R1
import Mathlib
namespace OMA.R_oeis_a123689_R1_H1_R1
open OMA.S_oeis_a123689
def H1 : Prop := a 21 = 332
def H2 : Prop := a 22 = 374 ∧ a 23 = 408 ∧ a 24 = 438 ∧ a 25 = 484
theorem main : H1 → H2 → OMA.R_oeis_a123689_R1.H1 := by
  intro h1 h2
  exact ⟨h1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩
end OMA.R_oeis_a123689_R1_H1_R1
