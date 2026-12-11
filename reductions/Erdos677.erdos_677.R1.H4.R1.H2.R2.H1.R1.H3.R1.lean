import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1
import Mathlib

-- Upstream Exact-Match Direct Child Reduction: Erdos677.erdos_677.R1.H4.R1.H2.R2.H1.R1.H3.R1
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1.H3
-- Lean version: 4.33.1
-- Credit: Ethan Cheung (@Ethan-prog-netizen)

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R1.H4.R1.H2.R2.H1.R1.H3.R1`, targeting
`OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1.H3`):

Splits the Wall 1B medium-`k` `(n + k)`-smooth regime (`7 <= k <= 16`) cleanly
at `n = 10 ^ 12` via `lt_or_ge`:
1. `H1`: finite 1T frontier regime `7 <= k <= 16` and `n < 10 ^ 12`.
2. `H2`: asymptotic regime `7 <= k <= 16` and `10 ^ 12 <= n`.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H3_R1

/-- Pure `Nat` dichotomy at `10 ^ 12`. -/
private lemma split_n_at_ten_pow_12 (n : ℕ) :
    n < 10 ^ 12 ∨ 10 ^ 12 ≤ n :=
  lt_or_ge n (10 ^ 12)

/-- Finite 1T frontier `(n + k)`-smooth regime `7 ≤ k ≤ 16` and `n < 10 ^ 12`. -/
def H1 : Prop :=
  ∀ m n k : ℕ, 7 ≤ k → k ≤ 16 → n < 10 ^ 12 → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Asymptotic `(n + k)`-smooth regime `7 ≤ k ≤ 16` and `10 ^ 12 ≤ n`. -/
def H2 : Prop :=
  ∀ m n k : ℕ, 7 ≤ k → k ≤ 16 → 10 ^ 12 ≤ n → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1.H3 := by
  intro h1 h2
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1.H3
  try dsimp only
  intro m n k hk7 hk16 hm hsmooth
  rcases split_n_at_ten_pow_12 n with hn_lt | hn_ge
  · exact h1 m n k hk7 hk16 hn_lt hm hsmooth
  · exact h2 m n k hk7 hk16 hn_ge hm hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1_H3_R1
