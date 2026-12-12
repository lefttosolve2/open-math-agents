import OMAStatements.S_mse_369562
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_369562.main := by
  intro P
  refine ⟨?_, ?_, ⟨Polynomial.X ^ 2 + Polynomial.X + 6, ?_⟩⟩
  · simp only [P, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
    norm_num
  · simp only [P, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
    norm_num
  · simp only [P]
    ring
