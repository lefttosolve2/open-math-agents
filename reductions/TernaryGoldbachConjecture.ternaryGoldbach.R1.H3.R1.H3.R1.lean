import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H3_R1
import Mathlib

namespace OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ x : ℕ, 2 * 10 ^ 21 < x → x ≤ 6 * 10 ^ 21 →
    ∃ p, Nat.Prime p ∧ p ≤ x ∧ x ≤ p + (4 * 10 ^ 18 - 4)

def H2 : Prop :=
  ∀ x : ℕ, 6 * 10 ^ 21 < x → x ≤ 10 ^ 27 →
    ∃ p, Nat.Prime p ∧ p ≤ x ∧ x ≤ p + (4 * 10 ^ 18 - 4)

theorem main : H1 → H2 → OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H3_R1.H3 := by
  intro h1 h2 x hlo hhi
  by_cases hc : x ≤ 6 * 10 ^ 21
  · exact h1 x hlo hc
  · exact h2 x (by omega) hhi

end OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H3_R1_H3_R1
