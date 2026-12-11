import OMAReductions.R_oeis_a216498_R1
import Mathlib
namespace OMA.R_oeis_a216498_R1_H3_R1
open OMA.S_oeis_a216498
def H1 : Prop := 2521081 ∈ S
def H2 : Prop := ∀ a ∈ S, a ≤ 2521081
theorem main : H1 → H2 → OMA.R_oeis_a216498_R1.H3 := by
  intro h1 h2
  exact ⟨h1, h2⟩
end OMA.R_oeis_a216498_R1_H3_R1
