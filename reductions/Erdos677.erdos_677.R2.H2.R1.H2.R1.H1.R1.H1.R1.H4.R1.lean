import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Upstream Exact-Match Direct Child Reduction: Erdos677.erdos_677.R2.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1
-- Target: OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1.H4
-- Lean version: 4.33.1
-- Credit: Ethan Cheung (@Ethan-prog-netizen)

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R2.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1`, targeting
`OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1.H4`):

Splits the `k = 6`, `R = 10` Diophantine subgoal
`(m + 1) * ... * (m + 6) ≠ 10 * ((n + 1) * ... * (n + 6))` for `n + 6 ≤ m`
into three disjoint bands via pure `Nat` arithmetic (`omega`):
1. `H1`: small finite leaf range `n < 1000`.
2. `H2`: medium finite range `1000 ≤ n < 10 ^ 12`.
3. `H3`: asymptotic range `10 ^ 12 ≤ n`.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1

/-- Pure `Nat` trichotomy partitioning `ℕ` into `n < 1000`,
    `1000 ≤ n < 10 ^ 12`, and `10 ^ 12 ≤ n`. -/
private lemma split_k6_r10_three_bands (n : ℕ) :
    n < 1000 ∨ (1000 ≤ n ∧ n < 10 ^ 12) ∨ 10 ^ 12 ≤ n := by
  by_cases h1 : n < 1000
  · exact Or.inl h1
  · by_cases h2 : n < 10 ^ 12
    · exact Or.inr (Or.inl ⟨by omega, h2⟩)
    · exact Or.inr (Or.inr (by omega))

/-- Ratio `R = 10` (`k = 6`) in the small finite leaf range `n < 1000`. -/
def H1 : Prop :=
  ∀ m n : ℕ, n + 6 ≤ m → n < 1000 →
    (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) ≠
      10 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6))

/-- Ratio `R = 10` (`k = 6`) in the medium finite range `1000 ≤ n < 10 ^ 12`. -/
def H2 : Prop :=
  ∀ m n : ℕ, n + 6 ≤ m → 1000 ≤ n → n < 10 ^ 12 →
    (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) ≠
      10 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6))

/-- Ratio `R = 10` (`k = 6`) in the asymptotic range `10 ^ 12 ≤ n`. -/
def H3 : Prop :=
  ∀ m n : ℕ, n + 6 ≤ m → 10 ^ 12 ≤ n →
    (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) ≠
      10 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6))

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 h3
  unfold OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1.H4
  try dsimp only
  intro m n hm
  rcases split_k6_r10_three_bands n with hn1 | ⟨hn2_lo, hn2_hi⟩ | hn3
  · exact h1 m n hm hn1
  · exact h2 m n hm hn2_lo hn2_hi
  · exact h3 m n hm hn3

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
