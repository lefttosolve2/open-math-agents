import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2
import Mathlib

-- Upstream Exact-Match Direct Child Reduction: Erdos677.erdos_677.R1.H4.R1.H2.R2.H3.R1
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2.H3
-- Lean version: 4.33.1
-- Credit: Ethan Cheung (@Ethan-prog-netizen)

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R1.H4.R1.H2.R2.H3.R1`, targeting
`OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2.H3`):

Splits the large-length Wall 2 regime (`29 <= k` and `324 * k <= m`) cleanly into
four disjoint regimes via pure `Nat` order dichotomies (`lt_or_ge`):
1. `H1`: linear corridor `324 * k <= m < 10 ^ 5 * k`.
2. `H2`: pure-`Nat` zero-gap quadratic strip `10 ^ 5 * k <= m <= 4 * k ^ 2`.
3. `H3`: super-cubic closure strip `4 * k ^ 2 < m` and `m ^ 10 <= k ^ 31`.
4. `H4`: high-`m` super-cubic tail `k ^ 31 < m ^ 10`.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1

/-- Pure `Nat` four-way partition of `m` along `10 ^ 5 * k`, `4 * k ^ 2`, and `k ^ 31`. -/
private lemma split_wall2_four_regimes (k m : ℕ) :
    m < 10 ^ 5 * k ∨
    (10 ^ 5 * k ≤ m ∧ m ≤ 4 * k ^ 2) ∨
    (4 * k ^ 2 < m ∧ m ^ 10 ≤ k ^ 31) ∨
    k ^ 31 < m ^ 10 := by
  rcases lt_or_ge m (10 ^ 5 * k) with h1 | h1
  · exact Or.inl h1
  · rcases lt_or_ge (4 * k ^ 2) m with h2 | h2
    · rcases lt_or_ge (k ^ 31) (m ^ 10) with h3 | h3
      · exact Or.inr (Or.inr (Or.inr h3))
      · exact Or.inr (Or.inr (Or.inl ⟨h2, h3⟩))
    · exact Or.inr (Or.inl ⟨h1, h2⟩)

/-- Linear Wall 2 corridor `29 ≤ k` and `324 * k ≤ m < 10 ^ 5 * k`. -/
def H1 : Prop :=
  ∀ m n k : ℕ, 29 ≤ k → 324 * k ≤ m → m < 10 ^ 5 * k → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Pure-`Nat` zero-gap quadratic strip `29 ≤ k` and `10 ^ 5 * k ≤ m ≤ 4 * k ^ 2`. -/
def H2 : Prop :=
  ∀ m n k : ℕ, 29 ≤ k → 10 ^ 5 * k ≤ m → m ≤ 4 * k ^ 2 → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Super-cubic closure strip `29 ≤ k`, `4 * k ^ 2 < m`, and `m ^ 10 ≤ k ^ 31`. -/
def H3 : Prop :=
  ∀ m n k : ℕ, 29 ≤ k → 4 * k ^ 2 < m → m ^ 10 ≤ k ^ 31 → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- High-`m` super-cubic tail `29 ≤ k` and `k ^ 31 < m ^ 10`. -/
def H4 : Prop :=
  ∀ m n k : ℕ, 29 ≤ k → k ^ 31 < m ^ 10 → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2.H3 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2.H3
  try dsimp only
  intro m n k hk29 hm324 hm hsmooth
  rcases split_wall2_four_regimes k m with
    hm_lin | ⟨hm_qlo, hm_qhi⟩ | ⟨hm_clo, hm_chi⟩ | hm_tail
  · exact h1 m n k hk29 hm324 hm_lin hm hsmooth
  · exact h2 m n k hk29 hm_qlo hm_qhi hm hsmooth
  · exact h3 m n k hk29 hm_clo hm_chi hm hsmooth
  · exact h4 m n k hk29 hm_tail hm hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1
