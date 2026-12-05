import OMAStatements.S_mo_270683
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_270683.main := fun a ha => ⟨fun x y hxy => by
    show a * x - 1 < a * y - 1
    nlinarith [mul_lt_mul_of_pos_left hxy (by linarith : (0:ℝ) < a)],
  fun x hx => ⟨by nlinarith, by linarith, by linarith [Real.sqrt_nonneg x]⟩, by
    have h1 : Filter.Tendsto (fun x : ℝ => a - x⁻¹) Filter.atTop (nhds (a - 0)) :=
      tendsto_const_nhds.sub tendsto_inv_atTop_zero
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with x hx
    field_simp⟩
