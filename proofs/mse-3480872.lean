import OMAStatements.S_mse_3480872
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3480872.main := by
  refine ⟨Polynomial.C (1 / 2), ?_, ?_⟩
  · intro h
    have h1 := congrArg (Polynomial.eval (1 : ℝ)) h
    norm_num [Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at h1
  · intro x
    norm_num [Polynomial.eval_C]
