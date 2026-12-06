import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1
import Mathlib

-- Upstream Exact-Match Direct Child Reduction: Erdos677.erdos_677.R1.H4.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1.H2
-- Lean version: 4.33.1
-- Credit: Ethan Cheung (@Ethan-prog-netizen)

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R1.H4.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1`, targeting
`OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1.H2`):

Splits the remaining finite prime-gap certificate regime (`500 <= k < 2 ^ 25` and `m < 324 * k`)
cleanly at `2000` via `lt_or_ge`:
1. `H1`: prime-ladder leaf regime `500 <= k < 2000` and `m < 324 * k`.
2. `H2`: remaining finite prime-gap regime `2000 <= k < 2 ^ 25` and `m < 324 * k`.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1

/-- Pure `Nat` dichotomy at `2000`. -/
private lemma split_k_at_2000 (k : ℕ) :
    k < 2000 ∨ 2000 ≤ k :=
  lt_or_ge k 2000

/-- Prime-ladder leaf regime `500 ≤ k < 2000` and `m < 324 * k`. -/
def H1 : Prop :=
  ∀ m n k : ℕ, 500 ≤ k → k < 2000 → m < 324 * k → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Remaining finite prime-gap regime `2000 ≤ k < 2 ^ 25` and `m < 324 * k`. -/
def H2 : Prop :=
  ∀ m n k : ℕ, 2000 ≤ k → k < 2 ^ 25 → m < 324 * k → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1.H2
  try dsimp only
  intro m n k hk500 hk_lt hm_lt hm hsmooth
  rcases split_k_at_2000 k with hk2000 | hk2000
  · exact h1 m n k hk500 hk2000 hm_lt hm hsmooth
  · exact h2 m n k hk2000 hk_lt hm_lt hm hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1
