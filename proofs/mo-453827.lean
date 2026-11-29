import OMAStatements.S_mo_453827
import Mathlib

open OMA.S_mo_453827 in
theorem OMA.solution : type_of% @OMA.S_mo_453827.main := by
  intro x hx
  have hpos : 0 < 1 - x ^ 2 := by
    nlinarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
  have hx2 : 1 - x ^ 2 ≠ 0 := hpos.ne'
  have hm : mollifier x = Real.exp (-1 / (1 - x ^ 2)) := by
    unfold mollifier
    rw [if_pos hx]
  have hev : mollifier =ᶠ[nhds x] fun y => Real.exp (-1 / (1 - y ^ 2)) := by
    have hopen : IsOpen {y : ℝ | |y| < 1} := isOpen_lt continuous_abs continuous_const
    filter_upwards [hopen.mem_nhds hx] with y hy
    unfold mollifier
    rw [if_pos hy]
  have hd1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := by
    have := (hasDerivAt_pow 2 x).const_sub 1
    simpa using this
  have hd2 : HasDerivAt (fun y : ℝ => -1 / (1 - y ^ 2))
      ((0 * (1 - x ^ 2) - -1 * -(2 * x)) / (1 - x ^ 2) ^ 2) x :=
    (hasDerivAt_const x (-1 : ℝ)).div hd1 hx2
  have hd3 : HasDerivAt (fun y : ℝ => Real.exp (-1 / (1 - y ^ 2)))
      (Real.exp (-1 / (1 - x ^ 2)) * ((0 * (1 - x ^ 2) - -1 * -(2 * x)) / (1 - x ^ 2) ^ 2)) x :=
    hd2.exp
  have hd4 : HasDerivAt mollifier
      (Real.exp (-1 / (1 - x ^ 2)) * ((0 * (1 - x ^ 2) - -1 * -(2 * x)) / (1 - x ^ 2) ^ 2)) x :=
    hd3.congr_of_eventuallyEq hev
  rw [hm]
  convert hd4 using 1
  ring
