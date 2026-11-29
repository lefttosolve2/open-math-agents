import OMAStatements.S_mo_453827
import Mathlib

open OMA.S_mo_453827

theorem OMA.solution : type_of% @OMA.S_mo_453827.main := by
  intro x hx
  have h1 : 0 < 1 - x ^ 2 := by
    have := abs_lt.1 hx
    nlinarith
  have hne : 1 - x ^ 2 ≠ 0 := h1.ne'
  have hev : (fun y => Real.exp (-1 / (1 - y ^ 2))) =ᶠ[nhds x] mollifier := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
    simp [mollifier, hy]
  have h2 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_sub 1
  have h3 : HasDerivAt (fun y : ℝ => -1 / (1 - y ^ 2)) ((-2 * x) / (1 - x ^ 2) ^ 2) x := by
    have := (hasDerivAt_const x (-1 : ℝ)).div h2 hne
    exact this.congr_deriv (by ring)
  have h4 := h3.exp
  have hm : mollifier x = Real.exp (-1 / (1 - x ^ 2)) := by simp [mollifier, hx]
  have h5 := h4.congr_of_eventuallyEq hev.symm
  exact h5.congr_deriv (by rw [hm]; ring)
