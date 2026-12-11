import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Upstream Direct Child Reduction: Erdos677.erdos_677.R1.H4.R1.H2.R20
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1.H2
-- Lean version: 4.33.1

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R20

/-- Vacuous smooth branch m + k < n + 10. -/
def H1 : Prop :=
  ∀ m n k : ℕ, 5 ≤ k → m + k < n + 10 → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Non-trivial smooth branch n + 10 <= m + k. -/
def H2 : Prop :=
  ∀ m n k : ℕ, 5 ≤ k → n + 10 ≤ m + k → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1_H4_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1.H2
  try dsimp only
  intro m n k hk hm hsmooth
  by_cases hvac : m + k < n + 10
  · exact h1 m n k hk hvac hm hsmooth
  · exact h2 m n k hk (by omega) hm hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R20
