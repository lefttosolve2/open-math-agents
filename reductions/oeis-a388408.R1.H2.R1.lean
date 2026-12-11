import OMAReductions.R_oeis_a388408_R1
import Mathlib
namespace OMA.R_oeis_a388408_R1_H2_R1
def H1 : Prop := _root_.OMA.S_oeis_a388408.IsTerm 2
def H2 : Prop := _root_.OMA.S_oeis_a388408.IsTermMinus 2
theorem main : H1 → H2 → OMA.R_oeis_a388408_R1.H2 := by
  intro h1 h2
  exact ⟨h1, h2⟩
end OMA.R_oeis_a388408_R1_H2_R1
