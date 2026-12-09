import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Upstream Exact-Match Direct Child Reduction: Erdos677.erdos_677.R1.H4.R1.H2.R2.H3.R1.H1.R1
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1.H1
-- Lean version: 4.33.1

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R1.H4.R1.H2.R2.H3.R1.H1.R1`, targeting
`OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1.H1`):

Splits the linear Wall 2 corridor (`29 <= k` and `324 * k <= m < 10 ^ 5 * k`)
cleanly into three disjoint `m`-regimes via pure `Nat` order dichotomies (`lt_or_ge`):
1. `H1`: low-`m` kernel-certifiable band `324 * k <= m < 25000`.
2. `H2`: mid-`m` kernel-certifiable band `25000 <= m < 50000`.
3. `H3`: upper linear Wall 2 corridor `50000 <= m < 10 ^ 5 * k`.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1

/-- Pure `Nat` three-way partition of `m` at `25000` and `50000`. -/
private lemma split_m_three (m : ℕ) :
    m < 25000 ∨ (25000 ≤ m ∧ m < 50000) ∨ 50000 ≤ m := by
  rcases lt_or_ge m 25000 with h1 | h1
  · exact Or.inl h1
  · rcases lt_or_ge m 50000 with h2 | h2
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr h2)

/-- Low-`m` linear Wall 2 leaf band `29 ≤ k` and `324 * k ≤ m < 25000`. -/
def H1 : Prop :=
  ∀ m n k : ℕ, 29 ≤ k → 324 * k ≤ m → m < 25000 → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Mid-`m` linear Wall 2 leaf band `29 ≤ k`, `324 * k ≤ m`, and `25000 ≤ m < 50000`. -/
def H2 : Prop :=
  ∀ m n k : ℕ, 29 ≤ k → 324 * k ≤ m → 25000 ≤ m → m < 50000 → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Upper linear Wall 2 corridor `29 ≤ k`, `324 * k ≤ m`, and `50000 ≤ m < 10 ^ 5 * k`. -/
def H3 : Prop :=
  ∀ m n k : ℕ, 29 ≤ k → 324 * k ≤ m → 50000 ≤ m → m < 10 ^ 5 * k → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1.H1 := by
  intro h1 h2 h3
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1.H1
  try dsimp only
  intro m n k hk29 hm324 hm_lt hm hsmooth
  rcases split_m_three m with hm1 | ⟨hm2_lo, hm2_hi⟩ | hm3
  · exact h1 m n k hk29 hm324 hm1 hm hsmooth
  · exact h2 m n k hk29 hm324 hm2_lo hm2_hi hm hsmooth
  · exact h3 m n k hk29 hm324 hm3 hm_lt hm hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H1_R1
