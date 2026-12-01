import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R2
import Mathlib

-- READY step Erdos3.erdos_3.variants.gowers.R2.H1 | PR 114943 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3s8x
lemma loglog_le (N : ℕ) (hN : 16 ≤ N) :
    0 < Real.log (Real.log N) ∧
    Real.log (Real.log N) ≤ 3 * (Nat.log 2 (Nat.log 2 N) : ℝ) ∧ 1 ≤ Nat.log 2 (Nat.log 2 N) := by
  set M := Nat.log 2 N with hM
  set L := Nat.log 2 M with hL
  have hM4 : 4 ≤ M := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 4 ≤ N)
  have hL1 : 1 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 1 ≤ M)
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hMr : (4:ℝ) ≤ M := by exact_mod_cast hM4
  have hLr : (1:ℝ) ≤ L := by exact_mod_cast hL1
  have h1 : N < 2 ^ M.succ := Nat.lt_pow_succ_log_self (by norm_num) N
  have h2 : (N:ℝ) < 2 ^ M.succ := by exact_mod_cast h1
  have h3 := Real.log_le_log hNpos h2.le
  rw [Real.log_pow] at h3
  push_cast at h3
  have hlogN : Real.log N ≤ 2 * M := by nlinarith
  have hlogNg : 1 < Real.log N := by
    have h16 : (16:ℝ) ≤ N := by exact_mod_cast hN
    have h4 := Real.log_le_log (by norm_num) h16
    have h16' : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16:ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  have hpos : 0 < Real.log (Real.log N) := Real.log_pos hlogNg
  have hMpos : (0:ℝ) < M := by linarith
  have h4 : M < 2 ^ L.succ := Nat.lt_pow_succ_log_self (by norm_num) M
  have h5 : (M:ℝ) < 2 ^ L.succ := by exact_mod_cast h4
  have h6 := Real.log_le_log hMpos h5.le
  rw [Real.log_pow] at h6
  push_cast at h6
  have h7 : Real.log (Real.log N) ≤ Real.log (2 * M) :=
    Real.log_le_log (by linarith) hlogN
  rw [Real.log_mul (by norm_num) hMpos.ne'] at h7
  refine ⟨hpos, ?_, hL1⟩
  nlinarith

lemma key (k : ℕ) (hk : 0 < k) (x L lg C Nn : ℝ) (hx : 0 ≤ x) (hL : 1 ≤ L) (hlg : 0 < lg)
    (hlgL : lg ≤ 3 * L) (hC : 0 ≤ C) (hN : 0 ≤ Nn)
    (h : x ^ k * L ≤ C ^ k * Nn ^ k) :
    x * lg ^ ((1:ℝ) / k) ≤ 3 * C * Nn := by
  have hy : 0 ≤ lg ^ ((1:ℝ) / k) := Real.rpow_nonneg hlg.le _
  have hyk : (lg ^ ((1:ℝ) / k)) ^ k = lg := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlg.le]
    have : (1:ℝ) / k * k = 1 := by field_simp
    rw [this, Real.rpow_one]
  have h2k : (3:ℝ) ≤ 3 ^ k := by
    calc (3:ℝ) = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hxl : 0 ≤ x * lg ^ ((1:ℝ) / k) := mul_nonneg hx hy
  have : (x * lg ^ ((1:ℝ) / k)) ^ k ≤ (3 * C * Nn) ^ k := by
    rw [mul_pow, hyk, mul_pow, mul_pow]
    have hxk : 0 ≤ x ^ k := pow_nonneg hx k
    have hCN : 0 ≤ C ^ k * Nn ^ k := by positivity
    calc x ^ k * lg ≤ x ^ k * (3 * L) := mul_le_mul_of_nonneg_left hlgL hxk
      _ = 3 * (x ^ k * L) := by ring
      _ ≤ 3 * (C ^ k * Nn ^ k) := by linarith
      _ ≤ 3 ^ k * (C ^ k * Nn ^ k) := mul_le_mul_of_nonneg_right h2k hCN
      _ = 3 ^ k * C ^ k * Nn ^ k := by ring
  exact (pow_le_pow_iff_left₀ hxl (by positivity) hk.ne').1 this

end LB3s8x

open Asymptotics Filter in
theorem OMA.solution : OMA.R_Erdos3_erdos_3_variants_gowers_R2.H1 := by
  intro h k hk
  obtain ⟨j, C, N₀, hj, hh⟩ := h k hk
  refine ⟨1 / (j:ℝ), by positivity, ?_⟩
  refine Asymptotics.IsBigO.of_bound (3 * C) ?_
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 16, fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have h16 : 16 ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨hpos, hll, hL⟩ := LB3s8x.loglog_le N h16
  have hLr : (1:ℝ) ≤ (Nat.log 2 (Nat.log 2 N) : ℝ) := by exact_mod_cast hL
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hh' : ((Erdos3.r k N : ℝ)) ^ j * (Nat.log 2 (Nat.log 2 N) : ℝ) ≤ (C:ℝ) ^ j * (N:ℝ) ^ j := by
    exact_mod_cast hh N hN0
  have := LB3s8x.key j hj (Erdos3.r k N : ℝ) (Nat.log 2 (Nat.log 2 N) : ℝ) (Real.log (Real.log N))
    C N (by positivity) hLr hpos hll (by positivity) hNpos.le hh'
  have hp : 0 < Real.log (Real.log N) ^ ((1:ℝ) / j) := Real.rpow_pos_of_pos hpos _
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  rw [Real.rpow_neg hpos.le]
  rw [← div_eq_mul_inv, ← mul_div_assoc, le_div_iff₀ hp]
  nlinarith [this]
