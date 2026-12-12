import OMAStatements.S_mse_4735839
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4735839.main := by
  intro x hx0 hb
  have h4 : Filter.Tendsto x Filter.atTop (nhds 4) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun n => norm_nonneg _) ?_
      (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ))
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 := hb n hn
    have h2 : 4 * (n : ℝ) / ((n : ℝ) ^ 3 + 1) ≤ 4 / n := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (sub_nonneg.mpr hn')]
    linarith
  have hs := (Real.continuous_sqrt.tendsto 4).comp h4
  have e : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [e] at hs
  exact hs
