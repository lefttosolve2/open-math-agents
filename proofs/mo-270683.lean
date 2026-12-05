import OMAStatements.S_mo_270683
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_270683.main := by
  intro a ha
  constructor
  · intro x y hxy
    have hapos : 0 < a := lt_trans (by norm_num) ha
    have hprod : 0 < a * (y - x) := mul_pos hapos (sub_pos.mpr hxy)
    dsimp
    linarith
  constructor
  · intro x hx
    have ha0 : 0 < a := lt_trans (by norm_num) ha
    have hx0 : 0 ≤ x := le_trans (by norm_num) hx
    have hax : 0 ≤ a * x := mul_nonneg (le_of_lt ha0) hx0
    have hsqrt : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have hax1 : 1 ≤ a * x := by
      have hmul : x ≤ a * x := by nlinarith
      linarith
    constructor
    · linarith
    constructor
    · linarith
    · linarith
  · have h_inv : Filter.Tendsto (fun x : ℝ => x⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
    have hconst : Filter.Tendsto (fun _ : ℝ => a) Filter.atTop (nhds a) := tendsto_const_nhds
    have h_sub := hconst.sub h_inv
    have heq : Filter.Eventually (fun x : ℝ => (a*x-1)/x = a - x⁻¹) Filter.atTop := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp
    rw [sub_zero] at h_sub
    apply h_sub.congr'
    filter_upwards [heq] with x hx using hx.symm
