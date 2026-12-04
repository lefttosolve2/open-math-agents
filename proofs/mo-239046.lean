import OMAStatements.S_mo_239046

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_239046.main := by
  have hhalf : Tendsto (fun r : ℝ => r / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hexp : Tendsto (fun r : ℝ => Real.exp (-(r / 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hhalf)
  have hbound : Tendsto (fun r : ℝ => 2 * Real.exp (-(r / 2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hexp.const_mul (2 : ℝ)
  have hrecip : Tendsto (fun r : ℝ => 1 / Real.cosh (r / 2)) atTop (𝓝 0) := by
    refine squeeze_zero (fun r => one_div_nonneg.mpr (Real.cosh_pos _).le) ?_ hbound
    intro r
    calc
      1 / Real.cosh (r / 2) ≤ 1 / (Real.exp (r / 2) / 2) := by
        apply one_div_le_one_div_of_le (by positivity)
        rw [Real.cosh_eq]
        linarith only [Real.exp_pos (-(r / 2))]
      _ = 2 * Real.exp (-(r / 2)) := by
        rw [div_div_eq_mul_div, one_mul, div_eq_mul_inv, ← Real.exp_neg]
  have heq : (fun r : ℝ => 1 / Real.cosh (r / 2)) =ᶠ[atTop]
      (fun r => 2 * Real.sinh (r / 2) / Real.sinh r) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hsinh : Real.sinh r = 2 * Real.sinh (r / 2) * Real.cosh (r / 2) := by
      calc
        Real.sinh r = Real.sinh (2 * (r / 2)) := by
          rw [show 2 * (r / 2) = r by ring]
        _ = _ := Real.sinh_two_mul (r / 2)
    have hne : 2 * Real.sinh (r / 2) ≠ 0 :=
      (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (by positivity))).ne'
    change 1 / Real.cosh (r / 2) = 2 * Real.sinh (r / 2) / Real.sinh r
    rw [hsinh]
    symm
    simpa only [mul_one] using mul_div_mul_left (1 : ℝ) (Real.cosh (r / 2)) hne
  simpa only [zero_pow (by decide : (4 : ℕ) ≠ 0)] using (hrecip.congr' heq).pow 4
