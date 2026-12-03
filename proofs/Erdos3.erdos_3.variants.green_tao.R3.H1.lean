import OMAReductions.R_Erdos3_erdos_3_variants_green_tao_R3
import Mathlib

-- READY step Erdos3.erdos_3.variants.green_tao.R3.H1 | PR 114541 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3s5a

lemma log_le_two_natlog (N : ℕ) (hN : 4 ≤ N) : Real.log N ≤ 2 * (Nat.log 2 N : ℝ) := by
  have h1 : N < 2 ^ (Nat.log 2 N).succ := Nat.lt_pow_succ_log_self (by norm_num) N
  have hL : 1 ≤ Nat.log 2 N := by
    have : 2 ^ 1 ≤ N := by omega
    exact (Nat.le_log_of_pow_le (by norm_num) this)
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h2 : (N:ℝ) < 2 ^ (Nat.log 2 N).succ := by exact_mod_cast h1
  have h3 := Real.log_le_log hNpos h2.le
  rw [Real.log_pow] at h3
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLr : (1:ℝ) ≤ Nat.log 2 N := by exact_mod_cast hL
  push_cast at h3
  nlinarith

lemma key (k : ℕ) (hk : 0 < k) (x L lg C Nn : ℝ) (hx : 0 ≤ x) (hL : 1 ≤ L) (hlg : 0 < lg)
    (hlgL : lg ≤ 2 * L) (hC : 0 ≤ C) (hN : 0 ≤ Nn)
    (h : x ^ k * L ≤ C ^ k * Nn ^ k) :
    x * lg ^ ((1:ℝ) / k) ≤ 2 * C * Nn := by
  have hy : 0 ≤ lg ^ ((1:ℝ) / k) := Real.rpow_nonneg hlg.le _
  have hyk : (lg ^ ((1:ℝ) / k)) ^ k = lg := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlg.le]
    have : (1:ℝ) / k * k = 1 := by field_simp
    rw [this, Real.rpow_one]
  have h2k : (2:ℝ) ≤ 2 ^ k := by
    calc (2:ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hxl : 0 ≤ x * lg ^ ((1:ℝ) / k) := mul_nonneg hx hy
  have : (x * lg ^ ((1:ℝ) / k)) ^ k ≤ (2 * C * Nn) ^ k := by
    rw [mul_pow, hyk, mul_pow, mul_pow]
    have hxk : 0 ≤ x ^ k := pow_nonneg hx k
    have hCN : 0 ≤ C ^ k * Nn ^ k := by positivity
    calc x ^ k * lg ≤ x ^ k * (2 * L) := mul_le_mul_of_nonneg_left hlgL hxk
      _ = 2 * (x ^ k * L) := by ring
      _ ≤ 2 * (C ^ k * Nn ^ k) := by linarith
      _ ≤ 2 ^ k * (C ^ k * Nn ^ k) := mul_le_mul_of_nonneg_right h2k hCN
      _ = 2 ^ k * C ^ k * Nn ^ k := by ring
  exact (pow_le_pow_iff_left₀ hxl (by positivity) hk.ne').1 this

end LB3s5a

open Asymptotics Filter in
theorem OMA.solution : OMA.R_Erdos3_erdos_3_variants_green_tao_R3.H1 := by
  rintro ⟨k, C, N₀, hk, h⟩
  refine ⟨1 / (k:ℝ), by positivity, ?_⟩
  refine Asymptotics.IsBigO.of_bound (2 * C) ?_
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 4, fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN4 : 4 ≤ N := le_trans (le_max_right _ _) hN
  have hL : 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 1 ≤ N)
  have hLr : (1:ℝ) ≤ Nat.log 2 N := by exact_mod_cast hL
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlg : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hh : ((Erdos3.r 4 N : ℝ)) ^ k * (Nat.log 2 N : ℝ) ≤ (C:ℝ) ^ k * (N:ℝ) ^ k := by
    exact_mod_cast h N hN0
  have := LB3s5a.key k hk (Erdos3.r 4 N : ℝ) (Nat.log 2 N : ℝ) (Real.log N) C N (by positivity) hLr hlg
    (LB3s5a.log_le_two_natlog N hN4) (by positivity) hNpos.le hh
  have hp : 0 < Real.log N ^ ((1:ℝ) / k) := Real.rpow_pos_of_pos hlg _
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  rw [Real.rpow_neg hlg.le]
  rw [← div_eq_mul_inv, ← mul_div_assoc, le_div_iff₀ hp]
  nlinarith [this]
