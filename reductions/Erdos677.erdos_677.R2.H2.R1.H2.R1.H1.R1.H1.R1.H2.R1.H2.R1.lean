import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Upstream Exact-Match Direct Child Reduction: Erdos677.erdos_677.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1
-- Target: OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2
-- Lean version: 4.33.1

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1`, targeting
`OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2`):

Splits the `k = 6`, `R = 5/2` intermediate finite range `1000 ≤ n < 10 ^ 12`
into three disjoint `n`-bands via pure `Nat` order trichotomy (`lt_or_ge`):
1. `H1`: kernel-decidable finite leaf band `1000 ≤ n < 2000`.
2. `H2`: medium finite band `2000 ≤ n < 10 ^ 6`.
3. `H3`: upper finite band `10 ^ 6 ≤ n < 10 ^ 12`.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-- Pure `Nat` trichotomy partitioning `1000 ≤ n < 10 ^ 12` into
    `1000 ≤ n < 2000`, `2000 ≤ n < 10 ^ 6`, and `10 ^ 6 ≤ n < 10 ^ 12`. -/
private lemma split_mid_three_bands {n : ℕ} (hlo : 1000 ≤ n) (hhi : n < 10 ^ 12) :
    (1000 ≤ n ∧ n < 2000) ∨ (2000 ≤ n ∧ n < 10 ^ 6) ∨ (10 ^ 6 ≤ n ∧ n < 10 ^ 12) := by
  rcases lt_or_ge n 2000 with h1 | h1
  · exact Or.inl ⟨hlo, h1⟩
  · rcases lt_or_ge n (10 ^ 6) with h2 | h2
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h2, hhi⟩)

/-- Ratio `R = 5/2` (`k = 6`) in the kernel-decidable leaf band `1000 ≤ n < 2000`. -/
def H1 : Prop :=
  ∀ m n : ℕ, n + 6 ≤ m → 1000 ≤ n → n < 2000 →
    2 * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6)) ≠
      5 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6))

/-- Ratio `R = 5/2` (`k = 6`) in the medium finite band `2000 ≤ n < 10 ^ 6`. -/
def H2 : Prop :=
  ∀ m n : ℕ, n + 6 ≤ m → 2000 ≤ n → n < 10 ^ 6 →
    2 * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6)) ≠
      5 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6))

/-- Ratio `R = 5/2` (`k = 6`) in the upper finite band `10 ^ 6 ≤ n < 10 ^ 12`. -/
def H3 : Prop :=
  ∀ m n : ℕ, n + 6 ≤ m → 10 ^ 6 ≤ n → n < 10 ^ 12 →
    2 * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6)) ≠
      5 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6))

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3
  unfold OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2
  try dsimp only
  intro m n hm hn_lo hn_hi
  rcases split_mid_three_bands hn_lo hn_hi with ⟨h1_lo, h1_hi⟩ | ⟨h2_lo, h2_hi⟩ | ⟨h3_lo, h3_hi⟩
  · exact h1 m n hm h1_lo h1_hi
  · exact h2 m n hm h2_lo h2_hi
  · exact h3 m n hm h3_lo h3_hi

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
