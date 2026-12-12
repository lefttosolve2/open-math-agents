import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1
import Mathlib

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1

def H1 : Prop := ∀ a b c : ℕ, 0<b → a.Coprime c → a^3+b^5=c^3 →
    3∣c-a → 465∣b ∧ 81*155^5∣c-a

def H2 : Prop := ∀ a b c : ℕ, 0<a → 0<b → a.Coprime c → a^3+b^5=c^3 →
    ¬3∣c-a → ∃ u v h q : ℕ, b=u*v ∧ c-a=u^5 ∧ c^2+c*a+a^2=v^5 ∧ u.Coprime v ∧
    h.Prime ∧ h∣u ∧ (h=5 ∨ 15∣h-1 ∨ 15∣h+1) ∧ q.Prime ∧ q∣v ∧ 15∣q-1 ∧ h≠q

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1.H3 := by
  intro ram unram a b c ha hb co e
  exact ⟨ram a b c hb co e,unram a b c ha hb co e⟩

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1
