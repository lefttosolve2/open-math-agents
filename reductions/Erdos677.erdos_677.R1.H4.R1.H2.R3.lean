import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Upstream Direct Child Reduction: Erdos677.erdos_677.R1.H4.R1.H2.R3
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1.H2
-- Lean version: 4.33.1

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R3

private lemma split_power_law_bands (m k : ℕ) :
    m ^ 10 < k ^ 34 ∨ (k ^ 34 ≤ m ^ 10 ∧ m ^ 10 ≤ k ^ 73) ∨ k ^ 73 < m ^ 10 := by
  by_cases hlo : m ^ 10 < k ^ 34
  · exact Or.inl hlo
  · by_cases hhi : m ^ 10 ≤ k ^ 73
    · exact Or.inr (Or.inl ⟨by omega, hhi⟩)
    · exact Or.inr (Or.inr (by omega))

/-- Low power-law regime: m ^ 10 < k ^ 34 (m < k^3.4). -/
def H1 : Prop :=
  ∀ m n k : ℕ, 5 ≤ k → n + k ≤ m → m ^ 10 < k ^ 34 →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Power-Law Wall-2 Middle Corridor: k ^ 34 <= m ^ 10 <= k ^ 73. -/
def H2 : Prop :=
  ∀ m n k : ℕ, 5 ≤ k → n + k ≤ m → k ^ 34 ≤ m ^ 10 → m ^ 10 ≤ k ^ 73 →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- High power-law tail: k ^ 73 < m ^ 10 (m > k^7.3). -/
def H3 : Prop :=
  ∀ m n k : ℕ, 5 ≤ k → n + k ≤ m → k ^ 73 < m ^ 10 →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R1_H4_R1.H2 := by
  intro h1 h2 h3
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1.H2
  try dsimp only
  intro m n k hk hm hsmooth
  rcases split_power_law_bands m k with hlo | ⟨hmid_lo, hmid_hi⟩ | hhi
  · exact h1 m n k hk hm hlo hsmooth
  · exact h2 m n k hk hm hmid_lo hmid_hi hsmooth
  · exact h3 m n k hk hm hhi hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R3
