import OMAStatements.S_mo_280607
import Mathlib

open OMA.S_mo_280607


theorem OMA.solution : type_of% @OMA.S_mo_280607.main := by
  intro n h
  have h1 := congrArg (Polynomial.eval (-1 : ℚ)) h
  rcases n with _ | n <;> norm_num at h1
