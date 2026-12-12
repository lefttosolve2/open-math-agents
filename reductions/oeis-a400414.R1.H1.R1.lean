import OMAReductions.R_oeis_a400414_R1
import Mathlib
namespace OMA.R_oeis_a400414_R1_H1_R1

open OMA.S_oeis_a400414
def H1 : Prop := advance^[13] 11 = 11
def H2 : Prop := (Finset.range 13).image (fun k => advance^[k] 11) = cycle
theorem main : H1 → H2 → OMA.R_oeis_a400414_R1.H1 := by
  intro h1 h2
  exact ⟨h1, h2⟩
end OMA.R_oeis_a400414_R1_H1_R1
