import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1

def H1 : Prop := FermatLastTheoremFor 7

def H2 : Prop := ∀a b c:ℕ, 0<b → 0<c → a.Coprime b → b^4+c^7≠a^4

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro flt diff a b c ap bp cop
  refine ⟨?_,fun cp => diff a b c bp cp cop⟩
  by_cases cz:c=0
  · subst c; simp [ap.ne',bp.ne']
  · exact flt a b c ap.ne' bp.ne' cz

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1
