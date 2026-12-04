import OMAStatements.S_mo_59638
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_59638.main := by
  refine ⟨Algebraic.countable ℤ ℝ, ?_⟩
  have h := transcendental_liouvilleNumber (m := 10) (by norm_num)
  simpa using h
