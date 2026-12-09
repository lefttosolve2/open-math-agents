import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Upstream Exact-Match Direct Child Reduction: Erdos677.erdos_677.R1.H4.R1.H2.R2.H1.R1.H3.R1.H1.R1
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H3_R1.H1
-- Lean version: 4.33.1

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R1.H4.R1.H2.R2.H1.R1.H3.R1.H1.R1`, targeting
`OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H3_R1.H1`):

Splits the Wall 1B medium-`k` finite 1T frontier regime (`7 <= k <= 16` and
`n < 10 ^ 12`) cleanly into three disjoint `m`-bands via pure `Nat` arithmetic
(`omega`):
1. `H1`: lower prime-power ladder leaf `7 <= k <= 16`, `n < 10 ^ 12`, and `m < 600`.
2. `H2`: middle prime-power ladder leaf `7 <= k <= 16`, `n < 10 ^ 12`, and `600 <= m < 1200`.
3. `H3`: remaining finite frontier `7 <= k <= 16`, `n < 10 ^ 12`, and `1200 <= m`.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H3_R1_H1_R1

/-- Pure `Nat` three-way split on `m` at `600` and `1200`. -/
private lemma split_m_k7_16 (m : ℕ) :
    m < 600 ∨ (600 ≤ m ∧ m < 1200) ∨ 1200 ≤ m := by
  omega

/-- Lower small-`m` leaf `7 ≤ k ≤ 16`, `n < 10 ^ 12`, and `m < 600`. -/
def H1 : Prop :=
  ∀ m n k : ℕ, 7 ≤ k → k ≤ 16 → n < 10 ^ 12 → m < 600 → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Middle small-`m` leaf `7 ≤ k ≤ 16`, `n < 10 ^ 12`, and `600 ≤ m < 1200`. -/
def H2 : Prop :=
  ∀ m n k : ℕ, 7 ≤ k → k ≤ 16 → n < 10 ^ 12 → 600 ≤ m → m < 1200 → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Remaining finite 1T frontier `7 ≤ k ≤ 16`, `n < 10 ^ 12`, and `1200 ≤ m`. -/
def H3 : Prop :=
  ∀ m n k : ℕ, 7 ≤ k → k ≤ 16 → n < 10 ^ 12 → 1200 ≤ m → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H3_R1.H1 := by
  intro h1 h2 h3
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H3_R1.H1
  try dsimp only
  intro m n k hk7 hk16 hn_lt hm hsmooth
  rcases split_m_k7_16 m with hm600 | ⟨hm600, hm1200⟩ | hm1200
  · exact h1 m n k hk7 hk16 hn_lt hm600 hm hsmooth
  · exact h2 m n k hk7 hk16 hn_lt hm600 hm1200 hm hsmooth
  · exact h3 m n k hk7 hk16 hn_lt hm1200 hm hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H3_R1_H1_R1
