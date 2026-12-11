import OMAReductions.R_oeis_a318698_R1
import Mathlib
namespace OMA.R_oeis_a318698_R1_H1_R1
open OMA.S_oeis_a318698
def H1 : Prop := Function.Injective (a 0)
def H2 : Prop := Function.Surjective (a 0)
theorem main : H1 → H2 → OMA.R_oeis_a318698_R1.H1 := by
  intro h1 h2
  exact ⟨h1, h2⟩
end OMA.R_oeis_a318698_R1_H1_R1
