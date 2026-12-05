import OMAStatements.S_mo_239046
import Mathlib

open Filter
open scoped Topology

private lemma half_limit : Tendsto (fun r : ℝ => r / 2) atTop atTop :=
  tendsto_id.atTop_div_const (by norm_num)

theorem OMA.solution : type_of% @OMA.S_mo_239046.main := by
  have hc : Tendsto Real.cosh atTop atTop := by
    apply tendsto_atTop_mono (f := fun x : ℝ => Real.exp x / 2)
    · intro x
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-x)]
    · exact Real.tendsto_exp_atTop.atTop_div_const (by norm_num)
  have h := (hc.comp half_limit).inv_tendsto_atTop
  have hp := h.pow 4
  apply (show Tendsto (fun r : ℝ => (Real.cosh (r / 2))⁻¹ ^ 4) atTop (𝓝 0) by simpa using hp).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hs : Real.sinh (r / 2) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr (by linarith))
  have hd : Real.sinh r = 2 * Real.sinh (r / 2) * Real.cosh (r / 2) := by
    convert Real.sinh_two_mul (r / 2) using 2 <;> ring
  rw [hd]
  field_simp [hs, (Real.cosh_pos _).ne']
  <;> ring
