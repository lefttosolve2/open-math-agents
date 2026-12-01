import OMAStatements.S_arxiv_2605_30499
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_30499.main := by
  intro Ω _ μ _ V β hβ
  have h := ProbabilityTheory.integrable_rpow_abs_mul_exp_of_mem_interior_integrableExpSet
    hβ (p := 1) zero_le_one
  refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
  have e1 : Real.exp (-V ω) ^ β = Real.exp (β * -V ω) := by
    rw [← Real.exp_mul, mul_comm]
  show |(-V ω)| ^ (1 : ℝ) * Real.exp (β * -V ω)
    = Real.exp (-V ω) ^ β * |Real.log (Real.exp (-V ω))|
  rw [e1, Real.rpow_one, Real.log_exp, mul_comm]
