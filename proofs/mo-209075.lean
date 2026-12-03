import OMAStatements.S_mo_209075
import Mathlib

open Filter in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_209075.main := by
  intro m q
  refine ⟨fun t => ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun t => (Real.sin t - Real.cos t + Real.exp (-t)) / 2)
        ((Real.cos t - -Real.sin t + Real.exp (-t) * -1) / 2) t :=
      (((Real.hasDerivAt_sin t).sub (Real.hasDerivAt_cos t)).add
        ((hasDerivAt_id' t).neg.exp)).div_const 2
    exact h1.congr_deriv (by simp only [m]; ring)
  · simp [m]
  · intro t; simp only [q, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · simp only [q, Real.sin_zero, Real.cos_zero, Real.sin_pi, Real.cos_pi]; norm_num
  · have h : (fun t => m t - q t) = fun t => Real.exp (-t) / 2 := by
      funext t; simp only [m, q]; ring
    rw [h]
    have := (Real.tendsto_exp_neg_atTop_nhds_zero).div_const 2
    simpa using this
