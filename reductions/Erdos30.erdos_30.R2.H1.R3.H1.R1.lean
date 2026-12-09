import OMAReductions.R_Erdos30_erdos_30_R2_H1_R3
import Mathlib.NumberTheory.Bertrand

-- Reduction Erdos30.erdos_30.R2.H1.R3.H1.R1 of step Erdos30.erdos_30.R2.H1.R3.H1

/-!
# Unconditional `δ > 1` closure and Baker–Harman–Pintz prime-gap split for Sidon doubling gluing

The target step `OMA.R_Erdos30_erdos_30_R2_H1_R3.H1` asks that for every `δ > 0`, eventually
`2 * (Erdos30.h (n ^ 2) : ℝ) ≤ Erdos30.h ((2 * n) ^ 2) + (n : ℝ) ^ δ`.

Inside this reduction we prove unconditionally:
1. **Unconditional closure of `1 < δ`** (`doubling_of_gt_one`): combining Bertrand's postulate
   (`Nat.exists_prime_lt_and_le_two_mul`), Ruzsa's prime Sidon construction
   (`OMA.R_Erdos30_erdos_30_R2.prime_lower`), and Lindström's upper bound
   (`OMA.R_Erdos30_erdos_30_R2.square_upper`) gives `2 * h(n²) - h((2n)²) ≤ n + 2 √n + 3 ≤ n^δ`
   eventually for every `δ > 1`.
2. **Ruzsa–Lindström prime-gap transfer on `1/2 < δ ≤ 1`** (`doubling_of_prime_gap`): any prime
   `p ∈ [2n - n^δ / 2, 2n]` yields `h((2n)²) ≥ p - 1 ≥ 2n - n^δ / 2 - 1`, which together with
   `2 * h(n²) ≤ 2n + 2 √n + 2` discharges `2 * h(n²) ≤ h((2n)²) + n^δ` once `2 √n + 3 ≤ n^δ / 2`.

This splits `0 < δ ≤ 1` cleanly at the Baker–Harman–Pintz (2001) prime-gap exponent `21/40`:
- `H1`: Published Baker–Harman–Pintz prime-gap existence on `21/40 < δ ≤ 1` (independent of
  `Erdos30.h`).
- `H2`: Sub-BHP Sidon doubling gluing on `0 < δ ≤ 21/40`.
-/

namespace OMA.R_Erdos30_erdos_30_R2_H1_R3_H1_R1

open Filter Erdos30

/-- Baker–Harman–Pintz prime-gap band (`21/40 < δ ≤ 1`): eventually every `n` admits a prime
`p ∈ [2n - n^δ / 2, 2n]`. -/
def H1 : Prop :=
  ∀ δ : ℝ, (21 : ℝ) / 40 < δ → δ ≤ 1 → ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 * n ∧ 2 * (n : ℝ) - (n : ℝ) ^ δ / 2 ≤ (p : ℝ)

/-- Sub-BHP Sidon doubling gluing (`0 < δ ≤ 21/40`). -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ (21 : ℝ) / 40 → ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
    2 * (h (n ^ 2) : ℝ) ≤ h ((2 * n) ^ 2) + (n : ℝ) ^ δ

section Proof

private lemma doubling_of_gt_one {δ : ℝ} (hδ : 1 < δ) :
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
      2 * (h (n ^ 2) : ℝ) ≤ h ((2 * n) ^ 2) + (n : ℝ) ^ δ := by
  have hpos : 0 < δ - 1 := by linarith
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (δ - 1)) atTop atTop :=
    (tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop (6 : ℝ))
  refine ⟨max K 1, fun n hn => ?_⟩
  have hnK : K ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hlow_p := OMA.R_Erdos30_erdos_30_R2.prime_lower p hp
  have hmono : (h (p ^ 2) : ℝ) ≤ (h ((2 * n) ^ 2) : ℝ) := by
    exact_mod_cast OMA.R_Erdos30_erdos_30_R2.h_mono (Nat.pow_le_pow_left hp2n 2)
  have hup := OMA.R_Erdos30_erdos_30_R2.square_upper n
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    rw [Real.sqrt_le_left (Nat.cast_nonneg n)]
    nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1]
  have hpow : 6 * (n : ℝ) ≤ (n : ℝ) ^ δ := by
    calc 6 * (n : ℝ) ≤ (n : ℝ) ^ (δ - 1) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (hK n hnK) hn_pos.le
      _ = (n : ℝ) ^ (δ - 1) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ δ := by rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hnpR : (n : ℝ) ≤ (p : ℝ) := by exact_mod_cast hnp.le
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  linarith

private lemma doubling_of_prime_gap {δ : ℝ} (hδ_lo : (1 : ℝ) / 2 < δ)
    (hgap : ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
      ∃ p : ℕ, p.Prime ∧ p ≤ 2 * n ∧ 2 * (n : ℝ) - (n : ℝ) ^ δ / 2 ≤ (p : ℝ)) :
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
      2 * (h (n ^ 2) : ℝ) ≤ h ((2 * n) ^ 2) + (n : ℝ) ^ δ := by
  obtain ⟨K₁, hK₁⟩ := hgap
  have hpos : 0 < δ - (1 : ℝ) / 2 := by linarith
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (δ - (1 : ℝ) / 2)) atTop atTop :=
    (tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop (10 : ℝ))
  refine ⟨max (max K₁ K₂) 1, fun n hn => ?_⟩
  have hnK1 : K₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnK2 : K₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  obtain ⟨p, hp, hp2n, hplo⟩ := hK₁ n hnK1
  have hlow_p := OMA.R_Erdos30_erdos_30_R2.prime_lower p hp
  have hmono : (h (p ^ 2) : ℝ) ≤ (h ((2 * n) ^ 2) : ℝ) := by
    exact_mod_cast OMA.R_Erdos30_erdos_30_R2.h_mono (Nat.pow_le_pow_left hp2n 2)
  have hup := OMA.R_Erdos30_erdos_30_R2.square_upper n
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn1)
  have hmul : 10 * Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ δ := by
    calc 10 * Real.sqrt (n : ℝ)
        ≤ (n : ℝ) ^ (δ - (1 : ℝ) / 2) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_right (hK₂ n hnK2) (Real.sqrt_nonneg _)
      _ = (n : ℝ) ^ (δ - (1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow]
      _ = (n : ℝ) ^ δ := by
          rw [← Real.rpow_add hn_pos]
          congr 1
          ring
  linarith

end Proof

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H1_R3.H1 := by
  intro h1 h2 δ hδ
  by_cases hgt1 : 1 < δ
  · exact doubling_of_gt_one hgt1
  · have hle1 : δ ≤ 1 := le_of_not_gt hgt1
    by_cases hbhp : (21 : ℝ) / 40 < δ
    · exact doubling_of_prime_gap (by linarith) (h1 δ hbhp hle1)
    · exact h2 δ hδ (le_of_not_gt hbhp)

end OMA.R_Erdos30_erdos_30_R2_H1_R3_H1_R1
