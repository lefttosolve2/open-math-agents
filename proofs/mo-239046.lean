import OMAStatements.S_mo_239046

namespace OMA.P_mo_239046

open OMA.S_mo_239046 Filter Topology

theorem solution :
    Tendsto (fun r : ℝ => (2 * Real.sinh (r / 2) / Real.sinh r) ^ 4)
      atTop (𝓝 0) := by
  have heq : (fun r : ℝ => (2 * Real.sinh (r / 2) / Real.sinh r) ^ 4) =ᶠ[atTop]
      fun r => (Real.cosh (r / 2))⁻¹ ^ 4 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hsinh : Real.sinh r = 2 * Real.sinh (r / 2) * Real.cosh (r / 2) := by
      have := Real.sinh_two_mul (r / 2)
      rw [show 2 * (r / 2) = r by ring] at this
      exact this
    have hsne : Real.sinh (r / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (half_pos hr)).ne'
    have hcne : Real.cosh (r / 2) ≠ 0 := (Real.cosh_pos _).ne'
    rw [hsinh]
    congr 1
    field_simp [hsne, hcne]
  rw [tendsto_congr' heq]
  have hcosh : Tendsto (fun r : ℝ => Real.cosh (r / 2)) atTop atTop := by
    have hhalf : Tendsto (fun r : ℝ => r / 2) atTop atTop :=
      tendsto_id.atTop_div_const (by norm_num)
    have hexp : Tendsto (fun u : ℝ => Real.exp u / 2) atTop atTop :=
      Real.tendsto_exp_atTop.atTop_div_const (by norm_num)
    refine tendsto_atTop_mono (fun r => ?_) (hexp.comp hhalf)
    dsimp only [Function.comp_def]
    rw [Real.cosh_eq]
    have : 0 < Real.exp (-(r / 2)) := Real.exp_pos _
    linarith
  have hinv : Tendsto (fun r : ℝ => (Real.cosh (r / 2))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hcosh
  simpa using hinv.pow 4

end OMA.P_mo_239046

theorem OMA.solution : type_of% @OMA.S_mo_239046.main := OMA.P_mo_239046.solution
