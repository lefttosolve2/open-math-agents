import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1
import Mathlib

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H1_R1

def H1 : Prop := ∀ b c j r : ℕ, 0<b → 2≤j → 3≤r →
    (∃ z : ℕ, c^r=z^2) → 1+b^j ≠ c^r

def H2 : Prop := ∀ b c j r : ℕ, 0<b → 0<c → j.Prime → r.Prime → j≠2 → r≠2 →
    (min j r=3 ∨ min j r=5 ∨ min j r=7) → 1+b^j ≠ c^r

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1.H1 := by
  intro square small b c j r hb hc hj hr cut
  rcases cut with h | ⟨hjp,hrp,hj2,hr2,hmin⟩
  · exact square b c j r hb (by omega) hr h
  · exact small b c j r hb hc hjp hrp hj2 hr2 hmin

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H1_R1
