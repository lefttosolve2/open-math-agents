import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Upstream Exact-Match Direct Child Reduction: Erdos677.erdos_677.R1.H4.R1.H2.R2.H3.R1.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3
-- Lean version: 4.33.1

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R1.H4.R1.H2.R2.H3.R1.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1`, targeting
`OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3`):

Splits the upper linear Wall 2 corridor (`29 <= k`, `324 * k <= m`, and
`800000 <= m < 10 ^ 5 * k`) cleanly into three disjoint `m`-regimes via pure
`Nat` order dichotomies (`lt_or_ge`):
1. `H1`: kernel-certifiable band `800000 <= m < 825000`.
2. `H2`: kernel-certifiable band `825000 <= m < 850000`.
3. `H3`: remaining upper linear Wall 2 corridor `850000 <= m < 10 ^ 5 * k`.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

/-- Pure `Nat` three-way partition of `m` at `825000` and `850000`. -/
private lemma split_m_three (m : ℕ) :
    m < 825000 ∨ (825000 ≤ m ∧ m < 850000) ∨ 850000 ≤ m := by
  rcases lt_or_ge m 825000 with h1 | h1
  · exact Or.inl h1
  · rcases lt_or_ge m 850000 with h2 | h2
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr h2)

/-- Linear Wall 2 leaf band `29 ≤ k`, `324 * k ≤ m`, and `800000 ≤ m < 825000`. -/
def H1 : Prop :=
  ∀ m n k : ℕ, 29 ≤ k → 324 * k ≤ m → 800000 ≤ m → m < 825000 → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Linear Wall 2 leaf band `29 ≤ k`, `324 * k ≤ m`, and `825000 ≤ m < 850000`. -/
def H2 : Prop :=
  ∀ m n k : ℕ, 29 ≤ k → 324 * k ≤ m → 825000 ≤ m → m < 850000 → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Remaining upper linear Wall 2 corridor `29 ≤ k`, `324 * k ≤ m`, and `850000 ≤ m < 10 ^ 5 * k`. -/
def H3 : Prop :=
  ∀ m n k : ℕ, 29 ≤ k → 324 * k ≤ m → 850000 ≤ m → m < 10 ^ 5 * k → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3
  try dsimp only
  intro m n k hk29 hm324 hm800k hm_lt hm hsmooth
  rcases split_m_three m with hm1 | ⟨hm2_lo, hm2_hi⟩ | hm3
  · exact h1 m n k hk29 hm324 hm800k hm1 hm hsmooth
  · exact h2 m n k hk29 hm324 hm2_lo hm2_hi hm hsmooth
  · exact h3 m n k hk29 hm324 hm3 hm_lt hm hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
