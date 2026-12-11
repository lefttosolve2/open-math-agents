import OMAReductions.R_oeis_a340708_R2
import Mathlib
namespace OMA.R_oeis_a340708_R2_H1_R1
def H1 : Prop := 22233 ∈ OMA.S_oeis_a340708.Denominators 19
def H2 : Prop := 39918 ∈ OMA.S_oeis_a340708.Denominators 20
theorem main : H1 → H2 → OMA.R_oeis_a340708_R2.H1 := by
  intro h1 h2
  exact ⟨h1, h2⟩
end OMA.R_oeis_a340708_R2_H1_R1
