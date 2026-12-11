import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Unconditional Proof of `TernaryGoldbachConjecture...H4.R1.H1` (`0 sorryAx`, Chebyshev `ψ–θ` Bridge)

Proves unconditionally for all `500 · 10 ^ 21 < x ≤ 10 ^ 27`:
1. `|ψ(x) - θ(x)| + |ψ(y) - θ(y)| ≤ 4 √(10^27) log(10^27) < 10^16` via `Chebyshev.theta_le_psi` and
   `Chebyshev.psi_sub_theta_le`.
2. `θ(x - (4·10^18 - 3)) < θ(x) → ∃ p, p.Prime ∧ p ≤ x ∧ x ≤ p + (4·10^18 - 4)` via
   `Chebyshev.theta_eq_sum_primesLE_log`.
-/

namespace AuxShortIntervalChebyshevBridge

open Finset Real
open scoped BigOperators

lemma log_10_pow_27_le_68 : Real.log (10 ^ 27 : ℝ) ≤ 68 := by
  have hexp : (10 : ℝ) ≤ Real.exp (5 / 2 : ℝ) := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2) 8
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hs
    norm_num at hs
    linarith
  have hpow27 : (10 : ℝ) ^ (27 : ℕ) ≤ (Real.exp (5 / 2 : ℝ)) ^ (27 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) hexp 27
  rw [← Real.exp_nat_mul] at hpow27
  have hmul_le : Real.exp ((27 : ℕ) * (5 / 2 : ℝ)) ≤ Real.exp 68 :=
    Real.exp_le_exp.mpr (by norm_num)
  have h10_27 : (10 ^ 27 : ℝ) ≤ Real.exp 68 := by
    simpa using hpow27.trans hmul_le
  calc Real.log (10 ^ 27 : ℝ)
      ≤ Real.log (Real.exp 68) := Real.log_le_log (by norm_num) h10_27
    _ = 68 := Real.log_exp 68

lemma abs_psi_sub_theta_lt_half_10_16 {t : ℝ} (ht1 : 1 ≤ t) (ht_hi : t ≤ 10 ^ 27) :
    |Chebyshev.psi t - Chebyshev.theta t| < (5 * 10 ^ 15 : ℝ) := by
  have ht_pos : 0 < t := by linarith
  have hle : Chebyshev.theta t ≤ Chebyshev.psi t := Chebyshev.theta_le_psi t
  rw [abs_of_nonneg (by linarith)]
  have hdiff : Chebyshev.psi t - Chebyshev.theta t ≤ 2 * Real.sqrt t * Real.log t :=
    Chebyshev.psi_sub_theta_le ht1
  have hsq_le : Real.sqrt t ≤ 32 * 10 ^ 12 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc t ≤ (10 ^ 27 : ℝ) := ht_hi
      _ ≤ (32 * 10 ^ 12 : ℝ) ^ 2 := by norm_num
  have hlog_le : Real.log t ≤ 68 :=
    (Real.log_le_log ht_pos ht_hi).trans log_10_pow_27_le_68
  have hsq_nn : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hprod_le : (2 * Real.sqrt t) * Real.log t ≤ (2 * (32 * 10 ^ 12 : ℝ)) * 68 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hsq_le (by norm_num)) hlog_le hlog_nn (by positivity)
  have hnum : (2 * (32 * 10 ^ 12 : ℝ)) * 68 < (5 * 10 ^ 15 : ℝ) := by norm_num
  linarith

lemma extract_prime_of_theta_lt {x y : ℕ} (hy_lt : Chebyshev.theta (y : ℝ) < Chebyshev.theta (x : ℝ)) :
    ∃ p, Nat.Prime p ∧ y < p ∧ p ≤ x := by
  rw [Chebyshev.theta_eq_sum_primesLE_log y, Chebyshev.theta_eq_sum_primesLE_log x] at hy_lt
  by_cases hex : ∃ p ∈ Nat.primesLE x, p ∉ Nat.primesLE y
  · rcases hex with ⟨p, hpx, hpy⟩
    rw [Nat.mem_primesLE] at hpx hpy
    have hgt : y < p := by
      by_contra hle
      exact hpy ⟨by omega, hpx.2⟩
    exact ⟨p, hpx.2, hgt, hpx.1⟩
  · exfalso
    have hsub : Nat.primesLE x ⊆ Nat.primesLE y := by
      intro p hp
      by_contra hnp
      exact hex ⟨p, hp, hnp⟩
    have hle : ∑ p ∈ Nat.primesLE x, Real.log (p : ℝ) ≤ ∑ p ∈ Nat.primesLE y, Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
      intro p hp _
      rw [Nat.mem_primesLE] at hp
      exact Real.log_nonneg (by exact_mod_cast hp.2.one_le)
    linarith

end AuxShortIntervalChebyshevBridge

open AuxShortIntervalChebyshevBridge in
theorem OMA.solution : OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro x hlo hhi
  set y : ℕ := x - (4 * 10 ^ 18 - 3)
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by
    have : 1 ≤ x := by omega
    exact_mod_cast this
  have hx_hi : (x : ℝ) ≤ (10 ^ 27 : ℝ) := by exact_mod_cast hhi
  have hy1_nat : 1 ≤ y := by
    dsimp [y]
    omega
  have hy_hi_nat : y ≤ 10 ^ 27 := by
    dsimp [y]
    omega
  have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy1_nat
  have hy_hi : (y : ℝ) ≤ (10 ^ 27 : ℝ) := by exact_mod_cast hy_hi_nat
  refine ⟨?_, ?_⟩
  · have hb1 := abs_psi_sub_theta_lt_half_10_16 hx1 hx_hi
    have hb2 := abs_psi_sub_theta_lt_half_10_16 hy1 hy_hi
    linarith
  · intro htheta_lt
    obtain ⟨p, hp, hy_lt_p, hp_le_x⟩ := extract_prime_of_theta_lt htheta_lt
    refine ⟨p, hp, hp_le_x, ?_⟩
    dsimp [y] at hy_lt_p
    omega
