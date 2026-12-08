import OMAStatements.S_mse_1710786
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1710786.main := by
  constructor
  · have hs : Filter.Tendsto (fun x : ℝ => Real.sin x / x) Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
      filter_upwards [Filter.eventually_gt_atTop 0] with x hx
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hx, div_le_iff₀ hx, inv_mul_cancel₀ hx.ne']
      exact Real.abs_sin_le_one x
    have h1 : Filter.Tendsto (fun x : ℝ => 1 / (1 + Real.sin x / x)) Filter.atTop (nhds (1 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add hs) (by norm_num)
    rw [show (1 : ℝ) / (1 + 0) = 1 by norm_num] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 1] with x hx
    have hx0 : x ≠ 0 := ne_of_gt (by linarith)
    rw [one_add_div hx0, one_div_div]
  · rintro ⟨L, hL⟩
    have hu : Filter.Tendsto (fun n : ℕ => 2 * Real.pi * n) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
    have hv : Filter.Tendsto (fun n : ℕ => 2 * Real.pi * n + Real.pi / 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ _ hu
    have e1 : ∀ n : ℕ, 1 / (1 + Real.cos (2 * Real.pi * n)) = 1 / 2 := by
      intro n
      rw [show 2 * Real.pi * (n : ℝ) = (n : ℝ) * (2 * Real.pi) by ring, Real.cos_nat_mul_two_pi]
      norm_num
    have e2 : ∀ n : ℕ, 1 / (1 + Real.cos (2 * Real.pi * n + Real.pi / 2)) = 1 := by
      intro n
      rw [Real.cos_add_pi_div_two, show 2 * Real.pi * (n : ℝ) = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi]
      norm_num
    have hL1 : L = 1 / 2 := tendsto_nhds_unique ((hL.comp hu).congr e1) tendsto_const_nhds
    have hL2 : L = 1 := tendsto_nhds_unique ((hL.comp hv).congr e2) tendsto_const_nhds
    linarith
