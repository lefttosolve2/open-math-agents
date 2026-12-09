import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Upstream Exact-Match Direct Child Reduction: Erdos677.erdos_677.R1.H4.R1.H2.R2.H1.R1.H4.R1
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1.H4
-- Lean version: 4.33.1

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R1.H4.R1.H2.R2.H1.R1.H4.R1`, targeting
`OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1.H4`):

Splits the Wall 1B upper-small-`k` `(n + k)`-smooth regime (`17 <= k <= 28`)
cleanly into three disjoint ranges via pure `Nat` arithmetic (`omega`):
1. `H1`: small-`m` prime-power certificate leaf `17 <= k <= 28` and `m < 2400`.
2. `H2`: finite 1T frontier regime `17 <= k <= 28`, `2400 <= m`, and `n < 10 ^ 12`.
3. `H3`: asymptotic regime `17 <= k <= 28`, `2400 <= m`, and `10 ^ 12 <= n`.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H4_R1

/-- Pure `Nat` three-way split on `m < 2400` and `n < 10 ^ 12`. -/
private lemma split_k17_28 (m n : ℕ) :
    m < 2400 ∨ (2400 ≤ m ∧ n < 10 ^ 12) ∨ (2400 ≤ m ∧ 10 ^ 12 ≤ n) := by
  omega

/-- Small-`m` prime-power certificate leaf `17 ≤ k ≤ 28` and `m < 2400`. -/
def H1 : Prop :=
  ∀ m n k : ℕ, 17 ≤ k → k ≤ 28 → m < 2400 → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Finite 1T frontier regime `17 ≤ k ≤ 28`, `2400 ≤ m`, and `n < 10 ^ 12`. -/
def H2 : Prop :=
  ∀ m n k : ℕ, 17 ≤ k → k ≤ 28 → 2400 ≤ m → n < 10 ^ 12 → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Asymptotic regime `17 ≤ k ≤ 28`, `2400 ≤ m`, and `10 ^ 12 ≤ n`. -/
def H3 : Prop :=
  ∀ m n k : ℕ, 17 ≤ k → k ≤ 28 → 2400 ≤ m → 10 ^ 12 ≤ n → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1.H4 := by
  intro h1 h2 h3
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1.H4
  try dsimp only
  intro m n k hk17 hk28 hm hsmooth
  rcases split_k17_28 m n with hm2400 | ⟨hm2400, hn_lt⟩ | ⟨hm2400, hn_ge⟩
  · exact h1 m n k hk17 hk28 hm2400 hm hsmooth
  · exact h2 m n k hk17 hk28 hm2400 hn_lt hm hsmooth
  · exact h3 m n k hk17 hk28 hm2400 hn_ge hm hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H4_R1
