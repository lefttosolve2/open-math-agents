import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Upstream Exact-Match Direct Child Reduction: Erdos677.erdos_677.R1.H4.R1.H2.R2.H1.R1.H2.R1
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1.H2
-- Lean version: 4.33.1

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R1.H4.R1.H2.R2.H1.R1.H2.R1`, targeting
`OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1.H2`):

Splits the Wall 1B `(n + 6)`-smooth `k = 6` regime cleanly into three disjoint
ranges via pure `Nat` arithmetic (`omega`):
1. `H1`: small-`m` certificate leaf `m < 180`.
2. `H2`: finite 10T frontier regime `180 <= m` and `n < 10 ^ 13`.
3. `H3`: asymptotic regime `180 <= m` and `10 ^ 13 <= n`.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H2_R1

/-- Pure `Nat` three-way split on `m < 180` and `n < 10 ^ 13`. -/
private lemma split_k6 (m n : ℕ) :
    m < 180 ∨ (180 ≤ m ∧ n < 10 ^ 13) ∨ (180 ≤ m ∧ 10 ^ 13 ≤ n) := by
  omega

/-- Small-`m` certificate leaf for `k = 6` (`m < 180`). -/
def H1 : Prop :=
  ∀ m n : ℕ, m < 180 → n + 6 ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m 6 → p ≤ n + 6) →
    Finset.lcmInterval m 6 ≠ Finset.lcmInterval n 6

/-- Finite 10T frontier `(n + 6)`-smooth regime `180 ≤ m` and `n < 10 ^ 13`. -/
def H2 : Prop :=
  ∀ m n : ℕ, 180 ≤ m → n < 10 ^ 13 → n + 6 ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m 6 → p ≤ n + 6) →
    Finset.lcmInterval m 6 ≠ Finset.lcmInterval n 6

/-- Asymptotic `(n + 6)`-smooth regime `180 ≤ m` and `10 ^ 13 ≤ n`. -/
def H3 : Prop :=
  ∀ m n : ℕ, 180 ≤ m → 10 ^ 13 ≤ n → n + 6 ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m 6 → p ≤ n + 6) →
    Finset.lcmInterval m 6 ≠ Finset.lcmInterval n 6

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 h3
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1.H2
  try dsimp only
  intro m n hm hsmooth
  rcases split_k6 m n with hm180 | ⟨hm180, hn_lt⟩ | ⟨hm180, hn_ge⟩
  · exact h1 m n hm180 hm hsmooth
  · exact h2 m n hm180 hn_lt hm hsmooth
  · exact h3 m n hm180 hn_ge hm hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H2_R1
