import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R1_H1_R1
import Mathlib

namespace OMAStretchedExp

open Filter Real

theorem summable (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) ^ 2 * exp (-c * (j : ℝ) ^ ε)) := by
  have hloglittle : log =o[atTop] fun x : ℝ => x ^ ε := isLittleO_log_rpow_atTop hε
  have hnat := hloglittle.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
  have hb := hnat.bound (c := c / 10) (by positivity)
  have hs : Summable (fun j : ℕ => ((((j : ℝ)) + 1) ^ 3)⁻¹) := by
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 3))
    exact h.congr (fun j => by push_cast; rfl)
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  filter_upwards [hb, Filter.eventually_ge_atTop 2] with j hj hj2
  simp only [Function.comp_apply] at hj
  have hjR : (0 : ℝ) < j := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hj2)
  have hj1R : (1 : ℝ) ≤ j := by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hj2)
  have hj2R : (2 : ℝ) ≤ j := by exact_mod_cast hj2
  have hlognn : 0 ≤ log (j : ℝ) := log_nonneg hj1R
  have hpownn : 0 ≤ (j : ℝ) ^ ε := rpow_nonneg hjR.le ε
  rw [Real.norm_of_nonneg hlognn, Real.norm_of_nonneg hpownn] at hj
  have hcj : 10 * log (j : ℝ) ≤ c * (j : ℝ) ^ ε := by nlinarith
  have hsquare : (j : ℝ) + 1 ≤ (j : ℝ) ^ 2 := by nlinarith
  have hlogsq : log ((j : ℝ) + 1) ≤ 2 * log (j : ℝ) := by
    calc
      log ((j : ℝ) + 1) ≤ log ((j : ℝ) ^ 2) := log_le_log (by positivity) hsquare
      _ = 2 * log (j : ℝ) := by rw [log_pow]; norm_num
  have hmain : 5 * log ((j : ℝ) + 1) ≤ c * (j : ℝ) ^ ε := by nlinarith
  have e5 : ((((j : ℝ)) + 1) ^ 5)⁻¹ = exp (-(5 * log ((j : ℝ) + 1))) := by
    have hpowlog : log (((j : ℝ) + 1) ^ 5) = 5 * log ((j : ℝ) + 1) := by
      rw [log_pow]
      norm_num
    rw [← hpowlog, Real.exp_neg, Real.exp_log (by positivity)]
  have hexp : exp (-c * (j : ℝ) ^ ε) ≤ ((((j : ℝ)) + 1) ^ 5)⁻¹ := by
    rw [e5]
    exact exp_le_exp.mpr (by linarith)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by positivity) _)
    (Real.exp_pos _).le)]
  calc
    ((j : ℝ) + 1) ^ 2 * exp (-c * (j : ℝ) ^ ε)
        ≤ ((j : ℝ) + 1) ^ 2 * ((((j : ℝ)) + 1) ^ 5)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp (pow_nonneg (by positivity) _)
    _ = ((((j : ℝ)) + 1) ^ 3)⁻¹ := by field_simp
end OMAStretchedExp

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R1_H1_R1.H2 :=
  fun c ε hc hε => OMAStretchedExp.summable c ε hc hε
