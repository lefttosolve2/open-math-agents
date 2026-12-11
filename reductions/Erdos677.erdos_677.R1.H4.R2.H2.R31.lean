import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Upstream Direct Child Reduction: Erdos677.erdos_677.R1.H4.R2.H2.R31
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R2.H2
-- Lean version: 4.33.1

namespace OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R31

/-- Vacuous separated dyadic cell branch m + 3 * k < 20. -/
def H1 : Prop :=
  ∀ n m k e : ℕ, 5 ≤ k → m + 3 * k < 20 → n + k ≤ m → k < 2 ^ (e + 1) →
    n / 2 ^ e < (n + k) / 2 ^ e →
    m / 2 ^ e < (m + k) / 2 ^ e →
    ¬ n / 2 ^ (e + 1) < (n + k) / 2 ^ (e + 1) →
    ¬ m / 2 ^ (e + 1) < (m + k) / 2 ^ (e + 1) →
    m / 2 ^ (e + 1) ≥ (n + k) / 2 ^ (e + 1) + 2 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

/-- Non-trivial separated dyadic cell branch 20 <= m + 3 * k. -/
def H2 : Prop :=
  ∀ n m k e : ℕ, 5 ≤ k → 20 ≤ m + 3 * k → n + k ≤ m → k < 2 ^ (e + 1) →
    n / 2 ^ e < (n + k) / 2 ^ e →
    m / 2 ^ e < (m + k) / 2 ^ e →
    ¬ n / 2 ^ (e + 1) < (n + k) / 2 ^ (e + 1) →
    ¬ m / 2 ^ (e + 1) < (m + k) / 2 ^ (e + 1) →
    m / 2 ^ (e + 1) ≥ (n + k) / 2 ^ (e + 1) + 2 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1_H4_R2.H2 := by
  intro h1 h2
  change ∀ n m k e : ℕ, 5 ≤ k → n + k ≤ m → k < 2 ^ (e + 1) →
    n / 2 ^ e < (n + k) / 2 ^ e →
    m / 2 ^ e < (m + k) / 2 ^ e →
    ¬ n / 2 ^ (e + 1) < (n + k) / 2 ^ (e + 1) →
    ¬ m / 2 ^ (e + 1) < (m + k) / 2 ^ (e + 1) →
    m / 2 ^ (e + 1) ≥ (n + k) / 2 ^ (e + 1) + 2 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)
  intro n m k e hk hnm hkB hnq hmq hnB hmB hsep
  by_cases hvac : m + 3 * k < 20
  · exact h1 n m k e hk hvac hnm hkB hnq hmq hnB hmB hsep
  · exact h2 n m k e hk (by omega) hnm hkB hnq hmq hnB hmB hsep

end OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R31
