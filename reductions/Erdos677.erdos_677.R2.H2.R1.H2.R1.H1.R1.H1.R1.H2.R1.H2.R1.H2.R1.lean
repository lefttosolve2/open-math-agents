import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Upstream Exact-Match Direct Child Reduction: Erdos677.erdos_677.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Target: OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2
-- Lean version: 4.33.1

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1`, targeting
`OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2`):

Partitions the `k = 6`, `R = 5/2` medium finite range `2000 ≤ n < 10 ^ 6`
into four disjoint `n`-bands via pure `Nat` arithmetic (`omega`):
1. `H1`: kernel-decidable finite leaf band `2000 ≤ n < 3000`.
2. `H2`: kernel-decidable finite leaf band `3000 ≤ n < 4000`.
3. `H3`: kernel-decidable finite leaf band `4000 ≤ n < 5000`.
4. `H4`: remaining medium finite band `5000 ≤ n < 10 ^ 6`.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-- Pure `Nat` four-way partition of `2000 ≤ n < 10 ^ 6`. -/
private lemma split_k6_r5_2_2000_to_1m {n : ℕ} (hlo : 2000 ≤ n) (hhi : n < 10 ^ 6) :
    (2000 ≤ n ∧ n < 3000) ∨
    (3000 ≤ n ∧ n < 4000) ∨
    (4000 ≤ n ∧ n < 5000) ∨
    (5000 ≤ n ∧ n < 10 ^ 6) := by
  by_cases c1 : n < 3000
  · exact Or.inl ⟨hlo, c1⟩
  · by_cases c2 : n < 4000
    · exact Or.inr (Or.inl ⟨by omega, c2⟩)
    · by_cases c3 : n < 5000
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, c3⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, hhi⟩))

/-- Ratio `R = 5/2` (`k = 6`) in the kernel-decidable leaf band `2000 ≤ n < 3000`. -/
def H1 : Prop :=
  ∀ m n : ℕ, n + 6 ≤ m → 2000 ≤ n → n < 3000 →
    2 * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6)) ≠
      5 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6))

/-- Ratio `R = 5/2` (`k = 6`) in the kernel-decidable leaf band `3000 ≤ n < 4000`. -/
def H2 : Prop :=
  ∀ m n : ℕ, n + 6 ≤ m → 3000 ≤ n → n < 4000 →
    2 * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6)) ≠
      5 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6))

/-- Ratio `R = 5/2` (`k = 6`) in the kernel-decidable leaf band `4000 ≤ n < 5000`. -/
def H3 : Prop :=
  ∀ m n : ℕ, n + 6 ≤ m → 4000 ≤ n → n < 5000 →
    2 * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6)) ≠
      5 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6))

/-- Ratio `R = 5/2` (`k = 6`) in the remaining finite band `5000 ≤ n < 10 ^ 6`. -/
def H4 : Prop :=
  ∀ m n : ℕ, n + 6 ≤ m → 5000 ≤ n → n < 10 ^ 6 →
    2 * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6)) ≠
      5 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6))

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2
  try dsimp only
  intro m n hm hn_lo hn_hi
  rcases split_k6_r5_2_2000_to_1m hn_lo hn_hi with
    ⟨a1, b1⟩ | ⟨a2, b2⟩ | ⟨a3, b3⟩ | ⟨a4, b4⟩
  · exact h1 m n hm a1 b1
  · exact h2 m n hm a2 b2
  · exact h3 m n hm a3 b3
  · exact h4 m n hm a4 b4

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
