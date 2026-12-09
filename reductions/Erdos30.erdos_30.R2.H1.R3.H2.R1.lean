import OMAReductions.R_Erdos30_erdos_30_R2_H1_R3
import Mathlib.NumberTheory.Bertrand

-- Reduction Erdos30.erdos_30.R2.H1.R3.H2.R1 of step Erdos30.erdos_30.R2.H1.R3.H2

/-!
# Bertrand middle-third prime construction, `δ > 1` closure, and Baker–Harman–Pintz split for Sidon gluing

The target step `OMA.R_Erdos30_erdos_30_R2_H1_R3.H2` asks that for every `δ > 0`, eventually every
`n` admits `p, r : ℕ` with `n = p + r`, `p.Prime`, `n ≤ 3 * p`, `3 * p ≤ 2 * n`, and
`(h (p ^ 2) : ℝ) + h (r ^ 2) ≤ h (n ^ 2) + (n : ℝ) ^ δ`.

Inside this reduction we prove unconditionally:
1. **Unconditional middle-third prime existence** (`exists_prime_middle_third`): for every `n ≥ 3`,
   applying Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`) to `n / 3` produces a prime
   `p` with `n ≤ 3 * p` and `3 * p ≤ 2 * n`.
2. **Unconditional closure of `1 < δ`** (`middle_third_of_gt_one`): combining the middle-third
   Bertrand prime `p` (with `r = n - p`), Lindström's upper bound
   (`OMA.R_Erdos30_erdos_30_R2.square_upper`), and Bertrand's lower bound on `h(n²)` yields
   `h(p²) + h(r²) - h(n²) ≤ n/2 + 2 √n + 3 ≤ n^δ` eventually for every `δ > 1`.
3. **Ruzsa–Lindström prime-gap transfer on `1/2 < δ ≤ 1`** (`middle_third_of_prime_gap`): any
   prime `q ∈ [n - n^δ / 2, n]` yields `h(n²) ≥ q - 1 ≥ n - n^δ / 2 - 1`, which together with the
   middle-third Bertrand split discharges the inequality once `2 √n + 3 ≤ n^δ / 2`.

This splits `0 < δ ≤ 1` cleanly at the Baker–Harman–Pintz (2001) prime-gap exponent `21/40`:
- `H1`: Published Baker–Harman–Pintz prime-gap existence on `21/40 < δ ≤ 1` (independent of
  `Erdos30.h`).
- `H2`: Sub-BHP middle-third Sidon prime gluing on `0 < δ ≤ 21/40`.
-/

namespace OMA.R_Erdos30_erdos_30_R2_H1_R3_H2_R1

open Filter Erdos30

/-- Baker–Harman–Pintz prime-gap band (`21/40 < δ ≤ 1`): eventually every `n` admits a prime
`q ∈ [n - n^δ / 2, n]`. -/
def H1 : Prop :=
  ∀ δ : ℝ, (21 : ℝ) / 40 < δ → δ ≤ 1 → ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
    ∃ q : ℕ, q.Prime ∧ q ≤ n ∧ (n : ℝ) - (n : ℝ) ^ δ / 2 ≤ (q : ℝ)

/-- Sub-BHP middle-third prime gluing (`0 < δ ≤ 21/40`). -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ (21 : ℝ) / 40 → ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
    ∃ p r : ℕ, n = p + r ∧ p.Prime ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
      (h (p ^ 2) : ℝ) + h (r ^ 2) ≤ h (n ^ 2) + (n : ℝ) ^ δ

section Proof

private lemma exists_prime_middle_third {n : ℕ} (hn : 3 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n := by
  have hm : n / 3 ≠ 0 := by omega
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 3) hm
  exact ⟨p, hp, by omega, by omega⟩

private lemma middle_third_of_gt_one {δ : ℝ} (hδ : 1 < δ) :
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
      ∃ p r : ℕ, n = p + r ∧ p.Prime ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
        (h (p ^ 2) : ℝ) + h (r ^ 2) ≤ h (n ^ 2) + (n : ℝ) ^ δ := by
  have hpos : 0 < δ - 1 := by linarith
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (δ - 1)) atTop atTop :=
    (tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop (6 : ℝ))
  refine ⟨max K 4, fun n hn => ?_⟩
  have hnK : K ≤ n := le_trans (le_max_left _ _) hn
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨p, hp, hlo3, hhi3⟩ := exists_prime_middle_third (by omega : 3 ≤ n)
  have hpn : p ≤ n := by omega
  let r := n - p
  have hpr : n = p + r := by omega
  have hrn : r ≤ n := Nat.sub_le n p
  obtain ⟨q, hq, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have hqn : q ≤ n := by omega
  have hlow_q := OMA.R_Erdos30_erdos_30_R2.prime_lower q hq
  have hmono : (h (q ^ 2) : ℝ) ≤ (h (n ^ 2) : ℝ) := by
    exact_mod_cast OMA.R_Erdos30_erdos_30_R2.h_mono (Nat.pow_le_pow_left hqn 2)
  have hup_p := OMA.R_Erdos30_erdos_30_R2.square_upper p
  have hup_r := OMA.R_Erdos30_erdos_30_R2.square_upper r
  have hsqrt_p : Real.sqrt (p : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hpn)
  have hsqrt_r : Real.sqrt (r : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hrn)
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    rw [Real.sqrt_le_left (Nat.cast_nonneg n)]
    nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (show 1 ≤ n by omega)]
  have hpow : 6 * (n : ℝ) ≤ (n : ℝ) ^ δ := by
    calc 6 * (n : ℝ) ≤ (n : ℝ) ^ (δ - 1) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (hK n hnK) hn_pos.le
      _ = (n : ℝ) ^ (δ - 1) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ δ := by rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hprR : (p : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hpr.symm
  have h2q : (n : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast (show n ≤ 2 * q by omega)
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  exact ⟨p, r, hpr, hp, hlo3, hhi3, by linarith⟩

private lemma middle_third_of_prime_gap {δ : ℝ} (hδ_lo : (1 : ℝ) / 2 < δ)
    (hgap : ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
      ∃ q : ℕ, q.Prime ∧ q ≤ n ∧ (n : ℝ) - (n : ℝ) ^ δ / 2 ≤ (q : ℝ)) :
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
      ∃ p r : ℕ, n = p + r ∧ p.Prime ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
        (h (p ^ 2) : ℝ) + h (r ^ 2) ≤ h (n ^ 2) + (n : ℝ) ^ δ := by
  obtain ⟨K₁, hK₁⟩ := hgap
  have hpos : 0 < δ - (1 : ℝ) / 2 := by linarith
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (δ - (1 : ℝ) / 2)) atTop atTop :=
    (tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop (10 : ℝ))
  refine ⟨max (max K₁ K₂) 3, fun n hn => ?_⟩
  have hnK1 : K₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnK2 : K₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨p, hp, hlo3, hhi3⟩ := exists_prime_middle_third hn3
  have hpn : p ≤ n := by omega
  let r := n - p
  have hpr : n = p + r := by omega
  have hrn : r ≤ n := Nat.sub_le n p
  obtain ⟨q, hq, hqn, hqlo⟩ := hK₁ n hnK1
  have hlow_q := OMA.R_Erdos30_erdos_30_R2.prime_lower q hq
  have hmono : (h (q ^ 2) : ℝ) ≤ (h (n ^ 2) : ℝ) := by
    exact_mod_cast OMA.R_Erdos30_erdos_30_R2.h_mono (Nat.pow_le_pow_left hqn 2)
  have hup_p := OMA.R_Erdos30_erdos_30_R2.square_upper p
  have hup_r := OMA.R_Erdos30_erdos_30_R2.square_upper r
  have hsqrt_p : Real.sqrt (p : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hpn)
  have hsqrt_r : Real.sqrt (r : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hrn)
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ n by omega))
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
  have hprR : (p : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hpr.symm
  exact ⟨p, r, hpr, hp, hlo3, hhi3, by linarith⟩

end Proof

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H1_R3.H2 := by
  intro h1 h2 δ hδ
  by_cases hgt1 : 1 < δ
  · exact middle_third_of_gt_one hgt1
  · have hle1 : δ ≤ 1 := le_of_not_gt hgt1
    by_cases hbhp : (21 : ℝ) / 40 < δ
    · exact middle_third_of_prime_gap (by linarith) (h1 δ hbhp hle1)
    · exact h2 δ hδ (le_of_not_gt hbhp)

end OMA.R_Erdos30_erdos_30_R2_H1_R3_H2_R1
