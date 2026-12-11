import OMAReductions.R_oeis_a145606_R1
import Mathlib
namespace OMA.R_oeis_a145606_R1_H1_R1

open OMA.S_oeis_a145606
def H1 : Prop := EffectiveABC → a 29 = 90550606380841216610
def H2 : Prop := EffectiveABC → a 30 = 205142063213188103639
theorem main : H1 → H2 → OMA.R_oeis_a145606_R1.H1 := by
  intro h1 h2 habc
  exact ⟨h1 habc, h2 habc⟩
end OMA.R_oeis_a145606_R1_H1_R1
