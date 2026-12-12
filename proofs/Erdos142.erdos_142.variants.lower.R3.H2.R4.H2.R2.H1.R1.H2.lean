import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R2_H1_R1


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


theorem m1_double_exponential_growth (B : ℕ) :
    ∀ᶠ m : ℕ in Filter.atTop,
      Real.exp ((B : ℝ) * (1 + (m : ℝ)^2)^B) ≤ (4 : ℝ)^(2^m : ℕ) := by
  let C := (B : ℝ)*(2 : ℝ)^B / Real.log 4
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hp := m1_poly_exp_eventual C (Real.log 2) 1 hlog2 (by norm_num) (2*B)
  have hn : Filter.Tendsto (fun m : ℕ => (m : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually hp, Filter.eventually_ge_atTop (1 : ℕ)] with m hm hm1
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hsquare : (1 : ℝ) ≤ (m : ℝ)^2 := by nlinarith only [hmr]
  have hpoly : (B : ℝ)*(1+(m : ℝ)^2)^B ≤
      (B : ℝ)*(2 : ℝ)^B*(m : ℝ)^(2*B) := by
    calc
      _ ≤ (B : ℝ)*(2*(m : ℝ)^2)^B :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1+(m : ℝ)^2)
            (by linarith only [hsquare]) B) (Nat.cast_nonneg B)
      _ = _ := by rw [mul_pow, ← pow_mul]; ring
  have hexp : Real.exp (-Real.log 2*(m : ℝ)) = ((2 : ℝ)^m)⁻¹ := by
    rw [show -Real.log 2*(m : ℝ) = -((m : ℝ)*Real.log 2) by ring]
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  simp only [Real.rpow_one, hexp] at hm
  have heq : (m : ℝ)^(2*B)*(C*((2 : ℝ)^m)⁻¹) =
      ((B : ℝ)*(2 : ℝ)^B*(m : ℝ)^(2*B))/((2 : ℝ)^m*Real.log 4) := by
    dsimp only [C]
    ring
  rw [heq] at hm
  have hlt : (B : ℝ)*(2 : ℝ)^B*(m : ℝ)^(2*B) < (2 : ℝ)^m*Real.log 4 :=
    (div_lt_one (by positivity : (0 : ℝ) < (2 : ℝ)^m*Real.log 4)).mp hm
  calc
    _ ≤ Real.exp ((2 : ℝ)^m*Real.log 4) := Real.exp_le_exp.mpr (hpoly.trans hlt.le)
    _ = (4 : ℝ)^(2^m : ℕ) := by
      have hcast : ((2^m : ℕ) : ℝ) = (2 : ℝ)^m := by norm_cast
      rw [← hcast, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R2_H1_R1.H2 := by
  intro B
  exact m1_double_exponential_growth B
