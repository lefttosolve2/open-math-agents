import OMAStatements.S_mse_1785662
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1785662.main := by
  intro t ht
  have hs : 0 < 1 - t := by linarith
  have hs' : (1 - t) ≠ 0 := ne_of_gt hs
  have ht1 : t - 1 ≠ 0 := ne_of_lt (by linarith)
  have h1 : Filter.Tendsto (fun y : ℝ => (1 - t) * y) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hs Filter.tendsto_id
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h1).const_mul (-1 / (1 - t) ^ 2)
  rw [mul_zero] at h2
  refine h2.congr fun y => ?_
  simp only [Function.comp_apply, pow_one]
  have e : -((1 - t) * y) = y * (t - 1) := by ring
  rw [e]
  field_simp <;> ring
