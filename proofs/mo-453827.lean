import OMAStatements.S_mo_453827
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_453827.main := by
  intro x hx
  have hb := abs_lt.mp hx
  have hx2 : 1 - x ^ 2 ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr hb.2) (neg_lt_iff_pos_add.mp hb.1)]
  have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := by
    have := (hasDerivAt_pow 2 x).const_sub 1
    norm_num at this
    exact this
  have h2 := (hasDerivAt_const x (-1 : ℝ)).div h1 hx2
  have h3 := h2.exp
  have heq : OMA.S_mo_453827.mollifier =ᶠ[nhds x] fun y => Real.exp (-1 / (1 - y ^ 2)) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
    unfold OMA.S_mo_453827.mollifier
    rw [if_pos hy]
  have h4 := h3.congr_of_eventuallyEq heq
  have hm : OMA.S_mo_453827.mollifier x = Real.exp (-1 / (1 - x ^ 2)) := by
    unfold OMA.S_mo_453827.mollifier
    rw [if_pos hx]
  rw [hm]
  exact h4.congr_deriv (by simp only [Pi.div_apply]; ring)
