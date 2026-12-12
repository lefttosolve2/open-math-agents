import OMAReductions.R_oeis_a003075_R1
import Mathlib
namespace OMA.R_oeis_a003075_R1_H1_R1

open OMA.S_oeis_a003075
def H1 : Prop := minSize 13 ≤ 45
def H2 : Prop := minSize 14 ≤ 51 ∧ minSize 15 ≤ 56 ∧ minSize 16 ≤ 60
theorem main : H1 → H2 → OMA.R_oeis_a003075_R1.H1 := by
  intro h1 h2
  exact ⟨h1, h2.1, h2.2.1, h2.2.2⟩
end OMA.R_oeis_a003075_R1_H1_R1
