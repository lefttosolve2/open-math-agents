import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib

namespace OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ n : ℕ, 4000000 < n → n ≤ 4340000 → Even n → ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q

def H2 : Prop :=
  ∀ n : ℕ, 4340000 < n → n ≤ 4670000 → Even n → ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q

def H3 : Prop :=
  ∀ n : ℕ, 4670000 < n → n ≤ 5000000 → Even n → ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q

def H4 : Prop :=
  ∀ n : ℕ, 5000000 < n → n ≤ 4 * 10 ^ 18 → Even n → ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q

theorem main : H1 → H2 → H3 → H4 → OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H2_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 n hlo hhi hev
  by_cases c1 : n ≤ 4340000
  · exact h1 n hlo c1 hev
  · by_cases c2 : n ≤ 4670000
    · exact h2 n (by omega) c2 hev
    · by_cases c3 : n ≤ 5000000
      · exact h3 n (by omega) c3 hev
      · exact h4 n (by omega) hhi hev

end OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1
