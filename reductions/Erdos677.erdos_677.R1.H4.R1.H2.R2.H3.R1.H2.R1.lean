import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Upstream Exact-Match Direct Child Reduction: Erdos677.erdos_677.R1.H4.R1.H2.R2.H3.R1.H2.R1
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1.H2
-- Lean version: 4.33.1

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R1.H4.R1.H2.R2.H3.R1.H2.R1`, targeting
`OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1.H2`):

Tightens the quadratic strip (`10 ^ 5 * k <= m <= 4 * k ^ 2`) by eliminating the
vacuous `k < 25000` range directly via `Nat` cancellation (`10 ^ 5 <= 4 * k`), and
splits the remaining regime cleanly at `k = 10 ^ 6`:
1. `H1`: finite quadratic strip `25000 <= k < 10 ^ 6` and `10 ^ 5 * k <= m <= 4 * k ^ 2`.
2. `H2`: asymptotic quadratic strip `10 ^ 6 <= k` and `10 ^ 5 * k <= m <= 4 * k ^ 2`.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H2_R1

/-- Eliminates `k < 25000` from `10 ^ 5 * k ≤ m ≤ 4 * k ^ 2`. -/
private lemma k_ge_25000 {m k : ℕ} (hk29 : 29 ≤ k)
    (hlo : 10 ^ 5 * k ≤ m) (hhi : m ≤ 4 * k ^ 2) :
    25000 ≤ k := by
  have h1 : 10 ^ 5 * k ≤ (4 * k) * k := by
    calc 10 ^ 5 * k ≤ m := hlo
      _ ≤ 4 * k ^ 2 := hhi
      _ = 4 * (k * k) := by rw [pow_two]
      _ = (4 * k) * k := by rw [← Nat.mul_assoc]
  have h2 : 10 ^ 5 ≤ 4 * k := Nat.le_of_mul_le_mul_right h1 (by omega)
  omega

/-- Pure `Nat` dichotomy at `10 ^ 6`. -/
private lemma split_k_at_million (k : ℕ) :
    k < 10 ^ 6 ∨ 10 ^ 6 ≤ k :=
  lt_or_ge k (10 ^ 6)

/-- Finite quadratic strip `25000 ≤ k < 10 ^ 6` and `10 ^ 5 * k ≤ m ≤ 4 * k ^ 2`. -/
def H1 : Prop :=
  ∀ m n k : ℕ, 25000 ≤ k → k < 10 ^ 6 → 10 ^ 5 * k ≤ m → m ≤ 4 * k ^ 2 → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Asymptotic quadratic strip `10 ^ 6 ≤ k` and `10 ^ 5 * k ≤ m ≤ 4 * k ^ 2`. -/
def H2 : Prop :=
  ∀ m n k : ℕ, 10 ^ 6 ≤ k → 10 ^ 5 * k ≤ m → m ≤ 4 * k ^ 2 → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1.H2
  try dsimp only
  intro m n k hk29 hm_lo hm_hi hm hsmooth
  have hk25k : 25000 ≤ k := k_ge_25000 hk29 hm_lo hm_hi
  rcases split_k_at_million k with hk_lt | hk_ge
  · exact h1 m n k hk25k hk_lt hm_lo hm_hi hm hsmooth
  · exact h2 m n k hk_ge hm_lo hm_hi hm hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H3_R1_H2_R1
