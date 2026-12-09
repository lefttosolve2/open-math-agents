import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Upstream Exact-Match Direct Child Reduction: Erdos677.erdos_677.R1.H4.R1.H2.R2.H3.R1.H3.R1
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1.H3
-- Lean version: 4.33.1

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R1.H4.R1.H2.R2.H3.R1.H3.R1`, targeting
`OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1.H3`):

Splits the super-cubic closure strip (`29 <= k`, `4 * k ^ 2 < m`, `m ^ 10 <= k ^ 31`)
cleanly at `m = k ^ 3` via `lt_or_ge`:
1. `H1`: sub-cubic strip `29 <= k` and `4 * k ^ 2 < m <= k ^ 3`.
2. `H2`: super-cubic closure window `29 <= k`, `k ^ 3 < m`, and `m ^ 10 <= k ^ 31`.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H3_R1

/-- Pure `Nat` dichotomy of `m` at `k ^ 3`. -/
private lemma split_m_at_k_cube (k m : ℕ) :
    k ^ 3 < m ∨ m ≤ k ^ 3 :=
  lt_or_ge (k ^ 3) m

/-- Sub-cubic strip `29 ≤ k` and `4 * k ^ 2 < m ≤ k ^ 3`. -/
def H1 : Prop :=
  ∀ m n k : ℕ, 29 ≤ k → 4 * k ^ 2 < m → m ≤ k ^ 3 → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Super-cubic closure window `29 ≤ k`, `k ^ 3 < m`, and `m ^ 10 ≤ k ^ 31`. -/
def H2 : Prop :=
  ∀ m n k : ℕ, 29 ≤ k → k ^ 3 < m → m ^ 10 ≤ k ^ 31 → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1.H3 := by
  intro h1 h2
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1.H3
  try dsimp only
  intro m n k hk29 hm_lo hm_hi hm hsmooth
  rcases split_m_at_k_cube k m with hgt | hle
  · exact h2 m n k hk29 hgt hm_hi hm hsmooth
  · exact h1 m n k hk29 hm_lo hle hm hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H3_R1
