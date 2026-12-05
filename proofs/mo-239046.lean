import OMAStatements.S_mo_239046

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_239046.main := by
  have hh : Tendsto (fun r : ℝ => r / 2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  have hc : Tendsto (fun r : ℝ => Real.cosh (r/2)) atTop atTop := by
    apply tendsto_atTop_mono (f := fun r : ℝ => Real.exp (r/2) / 2)
    · intro r
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-(r/2))]
    · exact (Real.tendsto_exp_atTop.comp hh).atTop_div_const (by norm_num)
  have ht := (tendsto_inv_atTop_zero.comp hc).pow 4
  apply Filter.Tendsto.congr' _ (by simpa using ht)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  rw [← inv_pow]
  have hs := (Real.sinh_pos_iff.mpr (half_pos hr)).ne'
  have hd : Real.sinh r = 2 * Real.sinh (r/2) * Real.cosh (r/2) := by
    convert Real.sinh_two_mul (r/2) using 2 <;> ring
  rw [hd]
  field_simp [hs, (Real.cosh_pos _).ne']
