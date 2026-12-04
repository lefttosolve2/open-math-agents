import OMAStatements.S_mo_438422
import Mathlib

open scoped BigOperators

 theorem OMA.solution : type_of% @OMA.S_mo_438422.main := by
  intro x y t hx hy ht
  unfold OMA.S_mo_438422.G
  have h4t : 0 < 4 * t := by positivity
  have hs : 0 < Real.sqrt (4 * Real.pi * t) := by
    have : 0 < 4 * Real.pi * t := by positivity
    exact Real.sqrt_pos.2 this
  have hi : 0 < (Real.sqrt (4 * Real.pi * t))⁻¹ := inv_pos.mpr hs
  have hden : 0 < 4 * t := by positivity
  have hsq : (x - y)^2 < (x + y)^2 := by
    nlinarith [mul_pos hx hy]
  have he : Real.exp (-((x + y)^2) / (4 * t)) <
      Real.exp (-((x - y)^2) / (4 * t)) := by
    apply Real.exp_lt_exp.mpr
    apply (div_lt_div_iff_of_pos_right hden).2
    nlinarith
  have he0 : 0 < Real.exp (-((x + y)^2) / (4 * t)) := Real.exp_pos _
  constructor
  · have hmul : (Real.sqrt (4 * Real.pi * t))⁻¹ *
        Real.exp (-((x + y)^2) / (4 * t)) <
        (Real.sqrt (4 * Real.pi * t))⁻¹ *
        Real.exp (-((x - y)^2) / (4 * t)) :=
      (mul_lt_mul_of_pos_left he hi)
    nlinarith
  · have hmul : (Real.sqrt (4 * Real.pi * t))⁻¹ *
        Real.exp (-((x + y)^2) / (4 * t)) > 0 := mul_pos hi he0
    nlinarith
