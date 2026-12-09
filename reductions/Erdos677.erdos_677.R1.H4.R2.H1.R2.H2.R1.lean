import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2_H1_R2
import Mathlib
-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2.H2
-- Lean version: 4.33.1

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R1.H4.R2.H1.R2.H2.R1`, targeting
`OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2.H2`):

Splits the large-exponent minimal adjacent dyadic-cell regime (`5 ≤ e`, `32 ≤ k`,
`k < 2 ^ (e + 1) ≤ 2 * k`, `m / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 1`)
into three disjoint dyadic-scale subgoals:
1. `H1`: concrete `e = 5` regime (`32 ≤ k ≤ 63`, adjacent 64-cells, `m - n ≤ 127 - k`).
2. `H2`: intermediate `6 ≤ e ≤ 7` regime (`64 ≤ k < 2 ^ (e + 1) ≤ 2 * k`).
3. `H3`: asymptotic `8 ≤ e` regime (`256 ≤ k < 2 ^ (e + 1) ≤ 2 * k`).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H2_R1

/-- Concrete `e = 5` minimal adjacent 64-cell regime (`32 ≤ k ≤ 63`). -/
def H1 : Prop :=
  ∀ n m k : ℕ, 32 ≤ k → k ≤ 63 → n + k ≤ m →
    n / 32 < (n + k) / 32 → m / 32 < (m + k) / 32 →
    n / 64 = (n + k) / 64 →
    m / 64 = n / 64 + 1 →
    (m + k) / 64 = n / 64 + 1 →
    m - n ≤ 127 - k →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

/-- Intermediate `6 ≤ e ≤ 7` minimal adjacent-cell regime (`64 ≤ k < 2 ^ (e + 1) ≤ 2 * k`). -/
def H2 : Prop :=
  ∀ n m k e : ℕ, 64 ≤ k → 6 ≤ e → e ≤ 7 → n + k ≤ m →
    k < 2 ^ (e + 1) → 2 ^ (e + 1) ≤ 2 * k →
    n / 2 ^ e < (n + k) / 2 ^ e → m / 2 ^ e < (m + k) / 2 ^ e →
    n / 2 ^ (e + 1) = (n + k) / 2 ^ (e + 1) →
    m / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 1 →
    (m + k) / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 1 →
    m - n ≤ 2 * 2 ^ (e + 1) - k - 1 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

/-- Asymptotic `8 ≤ e` minimal adjacent-cell regime (`256 ≤ k < 2 ^ (e + 1) ≤ 2 * k`). -/
def H3 : Prop :=
  ∀ n m k e : ℕ, 256 ≤ k → 8 ≤ e → n + k ≤ m →
    k < 2 ^ (e + 1) → 2 ^ (e + 1) ≤ 2 * k →
    n / 2 ^ e < (n + k) / 2 ^ e → m / 2 ^ e < (m + k) / 2 ^ e →
    n / 2 ^ (e + 1) = (n + k) / 2 ^ (e + 1) →
    m / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 1 →
    (m + k) / 2 ^ (e + 1) = n / 2 ^ (e + 1) + 1 →
    m - n ≤ 2 * 2 ^ (e + 1) - k - 1 →
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a)

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2.H2 := by
  intro h1 h2 h3
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2.H2
  try dsimp only
  intro n m k e hk he5 hnm hkB hB2k hnq hmq hndiv hmdiv hmkdiv hshift
  rcases (show e = 5 ∨ (6 ≤ e ∧ e ≤ 7) ∨ 8 ≤ e by omega) with rfl | ⟨he6, he7⟩ | he8
  · have h25 : (2 : ℕ) ^ 5 = 32 := by norm_num
    have h26 : (2 : ℕ) ^ (5 + 1) = 64 := by norm_num
    rw [h25] at hnq hmq
    rw [h26] at hkB hndiv hmdiv hmkdiv hshift
    have hk63 : k ≤ 63 := by omega
    have hshift5 : m - n ≤ 127 - k := by omega
    exact h1 n m k hk hk63 hnm hnq hmq hndiv hmdiv hmkdiv hshift5
  · have hB128 : 128 ≤ 2 ^ (e + 1) := by
      calc
        128 = 2 ^ 7 := by norm_num
        _ ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hk64 : 64 ≤ k := by omega
    exact h2 n m k e hk64 he6 he7 hnm hkB hB2k hnq hmq hndiv hmdiv hmkdiv hshift
  · have hB512 : 512 ≤ 2 ^ (e + 1) := by
      calc
        512 = 2 ^ 9 := by norm_num
        _ ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hk256 : 256 ≤ k := by omega
    exact h3 n m k e hk256 he8 hnm hkB hB2k hnq hmq hndiv hmdiv hmkdiv hshift

end OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H2_R1
