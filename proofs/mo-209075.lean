import OMAStatements.S_mo_209075
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_209075.main := by
  dsimp only
  refine ⟨?_, by norm_num, ?_, by norm_num, ?_⟩
  · intro t
    have h : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * (-1)) t := ((hasDerivAt_id t).neg).exp
    have e : Real.sin t - (Real.sin t - Real.cos t + Real.exp (-t))/2 = (Real.cos t - -Real.sin t + Real.exp (-t) * (-1))/2 := by ring
    rw [e]
    exact (((Real.hasDerivAt_sin t).sub (Real.hasDerivAt_cos t)).add h).div_const 2
  · intro t
    simp
  · have h : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    convert h.const_mul (1 / 2 : ℝ) using 1
    · funext t
      ring
    · norm_num
