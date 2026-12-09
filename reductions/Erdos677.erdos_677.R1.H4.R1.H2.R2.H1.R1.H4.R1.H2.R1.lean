import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H4_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Upstream Exact-Match Direct Child Reduction: Erdos677.erdos_677.R1.H4.R1.H2.R2.H1.R1.H4.R1.H2.R1
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H4_R1.H2
-- Lean version: 4.33.1

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R1.H4.R1.H2.R2.H1.R1.H4.R1.H2.R1`, targeting
`OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H4_R1.H2`):

Splits the Wall 1B upper-small-`k` finite 1T frontier regime (`17 <= k <= 28`,
`2400 <= m`, and `n < 10 ^ 12`) cleanly at `m = 3600` via `lt_or_ge`:
1. `H1`: prime-gap ladder leaf `17 <= k <= 28`, `2400 <= m < 3600`, and `n < 10 ^ 12`.
2. `H2`: remaining finite 1T frontier `17 <= k <= 28`, `3600 <= m`, and `n < 10 ^ 12`.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H4_R1_H2_R1

/-- Prime-gap ladder leaf `17 ≤ k ≤ 28`, `2400 ≤ m < 3600`, and `n < 10 ^ 12`. -/
def H1 : Prop :=
  ∀ m n k : ℕ, 17 ≤ k → k ≤ 28 → 2400 ≤ m → m < 3600 → n < 10 ^ 12 → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Remaining finite 1T frontier `17 ≤ k ≤ 28`, `3600 ≤ m`, and `n < 10 ^ 12`. -/
def H2 : Prop :=
  ∀ m n k : ℕ, 17 ≤ k → k ≤ 28 → 3600 ≤ m → n < 10 ^ 12 → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H4_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H4_R1.H2
  try dsimp only
  intro m n k hk17 hk28 hm2400 hn_lt hm hsmooth
  rcases lt_or_ge m 3600 with hm3600 | hm3600
  · exact h1 m n k hk17 hk28 hm2400 hm3600 hn_lt hm hsmooth
  · exact h2 m n k hk17 hk28 hm3600 hn_lt hm hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H4_R1_H2_R1
