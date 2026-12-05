import OMAStatements.S_mo_371999
import Mathlib

open OMA.S_mo_371999

theorem OMA.solution : type_of% @OMA.S_mo_371999.main := by
  intro a b
  have hd (t : ℝ) : deriv (fun t : ℝ => a * Real.cos t + b * Real.sin t) t =
      -a * Real.sin t + b * Real.cos t := by
    have h := (((Real.hasDerivAt_cos t).const_mul a).add
      ((Real.hasDerivAt_sin t).const_mul b)).deriv
    convert h using 1 <;> first | rfl | ring
  have hd2 (t : ℝ) : deriv (fun t : ℝ => -a * Real.sin t + b * Real.cos t) t =
      -a * Real.cos t - b * Real.sin t := by
    have h := (((Real.hasDerivAt_sin t).const_mul (-a)).add
      ((Real.hasDerivAt_cos t).const_mul b)).deriv
    convert h using 1 <;> first | rfl | ring
  have hf : deriv (fun t : ℝ => a * Real.cos t + b * Real.sin t) =
      fun t : ℝ => -a * Real.sin t + b * Real.cos t := funext hd
  constructor
  · intro t
    rw [hf, hd2]
    ring
  constructor
  · simp
  · rw [hd]
    simp