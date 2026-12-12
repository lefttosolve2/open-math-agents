import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R2_H1_R1

import Mathlib.Tactic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries

open scoped Topology
open Filter Real

theorem m1_poly_exp_eventual (C c e : ℝ) (hc : 0 < c) (he : 0 < e) (m : ℕ) :
    ∀ᶠ x : ℝ in atTop, x ^ m * (C * exp (-c * x ^ e)) < 1 := by
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    ((m : ℝ) / e) c hc).comp (tendsto_rpow_atTop he)).mul_const C
  have hzero : Tendsto (fun x : ℝ => x ^ m * (C * exp (-c * x ^ e)))
      atTop (𝓝 0) := by
    have ht' : Tendsto (fun x : ℝ =>
        (x ^ e) ^ ((m : ℝ) / e) * exp (-c * x ^ e) * C) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using ht
    apply ht'.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_mul hx,
      show e * ((m : ℝ) / e) = (m : ℝ) by field_simp [ne_of_gt he],
      Real.rpow_natCast]
    ring
  exact (tendsto_order.1 hzero).2 1 (by norm_num)

theorem m1_log_budget (C : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, 0 < r →
      (r : ℝ) ≤ (log (N : ℝ)) ^ 4 →
        C * (1 + log (r : ℝ)) ^ C ≤ log (N : ℝ) := by
  have ht : Tendsto (fun N : ℕ => log (log (N : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hg := ht.eventually
    (m1_poly_exp_eventual ((C : ℝ) * (5 : ℝ) ^ C) 1 1
      (by norm_num) (by norm_num) C)
  have hlarge := ht.eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hg, hlarge, eventually_ge_atTop (3 : ℕ)] with N hbound hx1 hN
  intro r hr hrN
  let x := log (log (N : ℝ))
  have hx : 1 ≤ x := hx1
  have hlogN : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast hr
  have hlogr : 0 ≤ log (r : ℝ) := log_nonneg (by exact_mod_cast hr)
  have hrl : log (r : ℝ) ≤ 4 * x := by
    have hh := log_le_log hrpos hrN
    simpa only [log_pow, Nat.cast_ofNat] using hh
  have hbase : 1 + log (r : ℝ) ≤ 5 * x := by linarith only [hrl, hx]
  have hpower : (1 + log (r : ℝ)) ^ C ≤ (5 * x) ^ C := by
    gcongr
  have hmul := mul_le_mul_of_nonneg_left hpower (show 0 ≤ (C : ℝ) by positivity)
  have he : exp (-x) = (log (N : ℝ))⁻¹ := by
    dsimp only [x]
    rw [exp_neg, exp_log hlogN]
  change x ^ C * ((C : ℝ) * 5 ^ C * exp (-1 * x ^ (1 : ℝ))) < 1 at hbound
  simp only [Real.rpow_one, neg_one_mul] at hbound
  rw [he] at hbound
  have hlt : (C : ℝ) * (5 * x) ^ C < log (N : ℝ) := by
    apply (div_lt_one hlogN).mp
    have heq : (C : ℝ) * (5 * x) ^ C / log (N : ℝ) =
        x ^ C * ((C : ℝ) * 5 ^ C * (log (N : ℝ))⁻¹) := by
      simp only [mul_pow, div_eq_mul_inv]
      ring
    rw [heq]
    exact hbound
  exact hmul.trans hlt.le
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R2_H1_R1.H2 := by
  intro C
  exact m1_log_budget C
