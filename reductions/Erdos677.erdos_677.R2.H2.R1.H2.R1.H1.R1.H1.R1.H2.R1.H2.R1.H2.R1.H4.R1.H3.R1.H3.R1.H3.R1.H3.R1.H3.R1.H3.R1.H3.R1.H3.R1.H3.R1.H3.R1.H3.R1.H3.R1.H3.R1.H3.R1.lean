import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Upstream Exact-Match Direct Child Reduction: Erdos677.erdos_677.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1
-- Target: OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3
-- Lean version: 4.33.1

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1`, targeting
`OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3`):

Partitions the `k = 6`, `R = 5/2` remaining medium finite range `33000 ≤ n < 10 ^ 6`
into three disjoint `n`-bands via pure `Nat` arithmetic (`omega`):
1. `H1`: kernel-decidable finite leaf band `33000 ≤ n < 34000`.
2. `H2`: kernel-decidable finite leaf band `34000 ≤ n < 35000`.
3. `H3`: remaining medium finite band `35000 ≤ n < 10 ^ 6`.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

/-- Pure `Nat` three-way partition of `33000 ≤ n < 10 ^ 6`. -/
private lemma split_k6_r5_2_33000_to_1m {n : ℕ} (hlo : 33000 ≤ n) (hhi : n < 10 ^ 6) :
    (33000 ≤ n ∧ n < 34000) ∨
    (34000 ≤ n ∧ n < 35000) ∨
    (35000 ≤ n ∧ n < 10 ^ 6) := by
  by_cases c1 : n < 34000
  · exact Or.inl ⟨hlo, c1⟩
  · by_cases c2 : n < 35000
    · exact Or.inr (Or.inl ⟨by omega, c2⟩)
    · exact Or.inr (Or.inr ⟨by omega, hhi⟩)

/-- Ratio `R = 5/2` (`k = 6`) in the kernel-decidable leaf band `33000 ≤ n < 34000`. -/
def H1 : Prop :=
  ∀ m n : ℕ, n + 6 ≤ m → 33000 ≤ n → n < 34000 →
    2 * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6)) ≠
      5 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6))

/-- Ratio `R = 5/2` (`k = 6`) in the kernel-decidable leaf band `34000 ≤ n < 35000`. -/
def H2 : Prop :=
  ∀ m n : ℕ, n + 6 ≤ m → 34000 ≤ n → n < 35000 →
    2 * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6)) ≠
      5 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6))

/-- Ratio `R = 5/2` (`k = 6`) in the remaining finite band `35000 ≤ n < 10 ^ 6`. -/
def H3 : Prop :=
  ∀ m n : ℕ, n + 6 ≤ m → 35000 ≤ n → n < 10 ^ 6 →
    2 * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6)) ≠
      5 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6))

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3
  unfold OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3
  try dsimp only
  intro m n hm hn_lo hn_hi
  rcases split_k6_r5_2_33000_to_1m hn_lo hn_hi with
    ⟨a1, b1⟩ | ⟨a2, b2⟩ | ⟨a3, b3⟩
  · exact h1 m n hm a1 b1
  · exact h2 m n hm a2 b2
  · exact h3 m n hm a3 b3

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
