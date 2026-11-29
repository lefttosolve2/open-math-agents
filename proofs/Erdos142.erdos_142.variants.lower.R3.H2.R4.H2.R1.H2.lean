import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R4.H2.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R3.H2.R4.H2.R1
-- Credit: @C3lly91

namespace OMA.GrokStretchedExp

open Filter Real

/-- `log x = o(x^ε)` implies `2 log j ≤ d · j^ε` for large `j`, hence
`exp(-d j^ε) ≤ j^{-2}`. The p-series with exponent `-2` is summable. -/
lemma summable_exp_neg_mul_rpow {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    Summable (fun j : ℕ ↦ exp (-d * (j : ℝ) ^ ε)) := by
  have hsmall :
      Tendsto (fun j : ℕ => log (j : ℝ) / (j : ℝ) ^ ε) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hle : ∀ᶠ j : ℕ in atTop, exp (-d * (j : ℝ) ^ ε) ≤ (j : ℝ) ^ (-(2 : ℝ)) := by
    filter_upwards [hsmall.eventually (Metric.ball_mem_nhds (0 : ℝ) (half_pos hd)),
      eventually_ge_atTop (1 : ℕ)] with j hj h1
    have hjpos : 0 < (j : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one h1)
    have hrpow : 0 < (j : ℝ) ^ ε := rpow_pos_of_pos hjpos _
    have hquot : log (j : ℝ) / (j : ℝ) ^ ε ≤ d / 2 :=
      (le_abs_self _).trans (mem_ball_zero_iff.mp hj).le
    have hlogle : log (j : ℝ) ≤ (d / 2) * (j : ℝ) ^ ε := (div_le_iff₀ hrpow).mp hquot
    have h2 : 2 * log (j : ℝ) ≤ d * (j : ℝ) ^ ε := by linarith
    have hneg : -d * (j : ℝ) ^ ε ≤ -(2 * log (j : ℝ)) := by linarith
    refine (exp_le_exp.mpr hneg).trans_eq ?_
    calc
      exp (-(2 * log (j : ℝ))) = exp (log (j : ℝ) * (-2 : ℝ)) := by ring_nf
      _ = (j : ℝ) ^ (-(2 : ℝ)) := (rpow_def_of_pos hjpos _).symm
  have hs : Summable (fun j : ℕ => (j : ℝ) ^ (-(2 : ℝ))) :=
    (summable_nat_rpow (p := -(2 : ℝ))).mpr (by norm_num)
  refine hs.of_norm_bounded_eventually_nat ?_
  filter_upwards [hle] with j hj
  simpa [norm_of_nonneg (exp_nonneg _)] using hj

theorem solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R1.H2 :=
  fun d ε hd hε => summable_exp_neg_mul_rpow hd hε

end OMA.GrokStretchedExp

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R1.H2 :=
  OMA.GrokStretchedExp.solution
