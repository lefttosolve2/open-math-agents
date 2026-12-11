import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib

namespace OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ x : ℕ, 350 * 10 ^ 21 < x → x ≤ 400 * 10 ^ 21 →
    ∃ p, Nat.Prime p ∧ p ≤ x ∧ x ≤ p + (4 * 10 ^ 18 - 4)

def H2 : Prop :=
  ∀ x : ℕ, 400 * 10 ^ 21 < x → x ≤ 450 * 10 ^ 21 →
    ∃ p, Nat.Prime p ∧ p ≤ x ∧ x ≤ p + (4 * 10 ^ 18 - 4)

def H3 : Prop :=
  ∀ x : ℕ, 450 * 10 ^ 21 < x → x ≤ 500 * 10 ^ 21 →
    ∃ p, Nat.Prime p ∧ p ≤ x ∧ x ≤ p + (4 * 10 ^ 18 - 4)

def H4 : Prop :=
  ∀ x : ℕ, 500 * 10 ^ 21 < x → x ≤ 10 ^ 27 →
    ∃ p, Nat.Prime p ∧ p ≤ x ∧ x ≤ p + (4 * 10 ^ 18 - 4)

theorem main : H1 → H2 → H3 → H4 → OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 x hlo hhi
  by_cases c1 : x ≤ 400 * 10 ^ 21
  · exact h1 x hlo c1
  · by_cases c2 : x ≤ 450 * 10 ^ 21
    · exact h2 x (by omega) c2
    · by_cases c3 : x ≤ 500 * 10 ^ 21
      · exact h3 x (by omega) c3
      · exact h4 x (by omega) hhi

end OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1
