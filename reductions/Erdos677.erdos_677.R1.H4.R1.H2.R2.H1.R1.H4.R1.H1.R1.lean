import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H4_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Upstream Exact-Match Direct Child Reduction: Erdos677.erdos_677.R1.H4.R1.H2.R2.H1.R1.H4.R1.H1.R1
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H4_R1.H1
-- Lean version: 4.33.1

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R1.H4.R1.H2.R2.H1.R1.H4.R1.H1.R1`, targeting
`OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H4_R1.H1`):

Splits the Wall 1B upper-small-`k` small-`m` band (`17 <= k <= 28` and `m < 2400`)
cleanly into two disjoint kernel-certifiable `m`-leaves via pure `Nat` order
dichotomy (`lt_or_ge`):
1. `H1`: lower prime-gap ladder leaf `17 <= k <= 28` and `m < 1200`.
2. `H2`: upper prime-gap ladder leaf `17 <= k <= 28` and `1200 <= m < 2400`.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H4_R1_H1_R1

/-- Lower small-`m` leaf `17 ≤ k ≤ 28` and `m < 1200`. -/
def H1 : Prop :=
  ∀ m n k : ℕ, 17 ≤ k → k ≤ 28 → m < 1200 → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Upper small-`m` leaf `17 ≤ k ≤ 28` and `1200 ≤ m < 2400`. -/
def H2 : Prop :=
  ∀ m n k : ℕ, 17 ≤ k → k ≤ 28 → 1200 ≤ m → m < 2400 → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H4_R1.H1 := by
  intro h1 h2
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H4_R1.H1
  try dsimp only
  intro m n k hk17 hk28 hm2400 hm hsmooth
  rcases lt_or_ge m 1200 with hm1200 | hm1200
  · exact h1 m n k hk17 hk28 hm1200 hm hsmooth
  · exact h2 m n k hk17 hk28 hm1200 hm2400 hm hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H4_R1_H1_R1
