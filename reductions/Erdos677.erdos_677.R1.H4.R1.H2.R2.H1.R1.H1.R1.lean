import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Upstream Exact-Match Direct Child Reduction: Erdos677.erdos_677.R1.H4.R1.H2.R2.H1.R1.H1.R1
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1.H1
-- Lean version: 4.33.1

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R1.H4.R1.H2.R2.H1.R1.H1.R1`, targeting
`OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1.H1`):

Splits the Wall 1B `(n + 5)`-smooth `k = 5` regime cleanly into three disjoint
ranges via pure `Nat` arithmetic (`omega`):
1. `H1`: small-`m` certificate leaf `m < 150`.
2. `H2`: finite 10T frontier regime `150 <= m` and `n < 10 ^ 13`.
3. `H3`: asymptotic regime `150 <= m` and `10 ^ 13 <= n`.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H1_R1

/-- Pure `Nat` three-way split on `m < 150` and `n < 10 ^ 13`. -/
private lemma split_k5 (m n : ℕ) :
    m < 150 ∨ (150 ≤ m ∧ n < 10 ^ 13) ∨ (150 ≤ m ∧ 10 ^ 13 ≤ n) := by
  omega

/-- Small-`m` certificate leaf for `k = 5` (`m < 150`). -/
def H1 : Prop :=
  ∀ m n : ℕ, m < 150 → n + 5 ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m 5 → p ≤ n + 5) →
    Finset.lcmInterval m 5 ≠ Finset.lcmInterval n 5

/-- Finite 10T frontier `(n + 5)`-smooth regime `150 ≤ m` and `n < 10 ^ 13`. -/
def H2 : Prop :=
  ∀ m n : ℕ, 150 ≤ m → n < 10 ^ 13 → n + 5 ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m 5 → p ≤ n + 5) →
    Finset.lcmInterval m 5 ≠ Finset.lcmInterval n 5

/-- Asymptotic `(n + 5)`-smooth regime `150 ≤ m` and `10 ^ 13 ≤ n`. -/
def H3 : Prop :=
  ∀ m n : ℕ, 150 ≤ m → 10 ^ 13 ≤ n → n + 5 ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m 5 → p ≤ n + 5) →
    Finset.lcmInterval m 5 ≠ Finset.lcmInterval n 5

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 h3
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1.H1
  try dsimp only
  intro m n hm hsmooth
  rcases split_k5 m n with hm150 | ⟨hm150, hn_lt⟩ | ⟨hm150, hn_ge⟩
  · exact h1 m n hm150 hm hsmooth
  · exact h2 m n hm150 hn_lt hm hsmooth
  · exact h3 m n hm150 hn_ge hm hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H1_R1
