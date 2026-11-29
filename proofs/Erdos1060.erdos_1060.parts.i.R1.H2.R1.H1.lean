import OMAReductions.R_Erdos1060_erdos_1060_parts_i_R1_H2_R1
import Mathlib

namespace Erdos1060Transfer

private theorem loglog_le (n : ℕ) (hn : 16 ≤ n) :
    Real.log (Real.log (n : ℝ)) ≤ 3 * (Nat.log 2 (Nat.log 2 n) : ℝ) ∧
      0 < Real.log (Real.log (n : ℝ)) := by
  set a := Nat.log 2 n with ha
  set b := Nat.log 2 a with hb
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : n < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have ha2 : 4 ≤ a := by
    rw [ha]
    exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by norm_num; omega)
  have hlt2 : a < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
  have hb1 : 1 ≤ b := by
    rw [hb]
    exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by norm_num; omega)
  have e1 : Real.log (n : ℝ) ≤ (a : ℝ) + 1 := by
    have h : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (a + 1)) := by
      apply Real.log_le_log hn0
      exact_mod_cast hlt.le
    rw [Real.log_pow] at h
    have : ((a + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((a + 1 : ℕ) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    push_cast at this h
    linarith
  have e0 : 1 < Real.log (n : ℝ) := by
    have h : Real.log ((16 : ℝ)) ≤ Real.log (n : ℝ) := by
      apply Real.log_le_log (by norm_num)
      exact_mod_cast hn
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    linarith
  have e2 : Real.log ((a : ℝ) + 1) ≤ (b : ℝ) + 1 := by
    have h : Real.log ((a : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (b + 1)) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast hlt2
    rw [Real.log_pow] at h
    have : ((b + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((b + 1 : ℕ) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    push_cast at this h
    linarith
  have e3 : Real.log (Real.log (n : ℝ)) ≤ Real.log ((a : ℝ) + 1) :=
    Real.log_le_log (by linarith) e1
  have hb1' : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  exact ⟨by linarith, Real.log_pos e0⟩

end Erdos1060Transfer

open Erdos1060Transfer in
open scoped ArithmeticFunction.sigma in
theorem OMA.solution : OMA.R_Erdos1060_erdos_1060_parts_i_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1060_erdos_1060_parts_i_R1_H2_R1.H1
  intro h m hm
  obtain ⟨N, hN⟩ := h (3 * m) (by omega)
  refine ⟨max N 16, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hn
  have hc := hN n hnN
  obtain ⟨hll, hllpos⟩ := loglog_le n hn16
  set L := Nat.log 2 (Nat.log 2 n) with hL
  have hfil : (n.divisors.filter fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n) =
      (n.divisors.filter fun k => 2 ≤ k ∧ k ≤ Nat.sqrt n ∧ k * ∑ d ∈ k.divisors, d = n) := by
    ext k
    simp only [Finset.mem_filter, Nat.mem_divisors, ArithmeticFunction.sigma_one_apply]
    constructor
    · rintro ⟨⟨hk, hn0⟩, hs, he⟩
      refine ⟨⟨hk, hn0⟩, ?_, hs, he⟩
      rcases Nat.lt_or_ge k 2 with h2 | h2
      · exfalso
        have hk0 : k ≠ 0 := by
          rintro rfl
          simp at hk
          omega
        have hk1 : k = 1 := by omega
        subst hk1
        simp at he
        omega
      · exact h2
    · rintro ⟨hd, -, hs, he⟩
      exact ⟨hd, hs, he⟩
  rw [hfil]
  set c := (n.divisors.filter fun k => 2 ≤ k ∧ k ≤ Nat.sqrt n ∧ k * ∑ d ∈ k.divisors, d = n).card
    with hcdef
  have hL1 : 1 ≤ L := by
    have h4 : 4 ≤ Nat.log 2 n :=
      (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by norm_num; omega)
    exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by norm_num; omega)
  have hE : 0 < 3 * m * L := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hcR : (c : ℝ) ^ (3 * m * L) ≤ (n : ℝ) := by exact_mod_cast hc
  have step1 : (c : ℝ) ≤ (n : ℝ) ^ (1 / ((3 * m * L : ℕ) : ℝ)) := by
    have h0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have := Real.rpow_le_rpow (by positivity) hcR
      (by positivity : (0 : ℝ) ≤ 1 / ((3 * m * L : ℕ) : ℝ))
    rwa [one_div, Real.pow_rpow_inv_natCast h0 hE.ne', ← one_div] at this
  refine le_trans step1 (Real.rpow_le_rpow_of_exponent_le hn1 ?_)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hd1 : 0 < (m : ℝ) * Real.log (Real.log (n : ℝ)) := by positivity
  apply one_div_le_one_div_of_le hd1
  push_cast
  nlinarith
