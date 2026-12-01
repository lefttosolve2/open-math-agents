import OMAStatements.S_mo_239175

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_239175.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ring
  · ring
  · ring
  · intro h
    have h₄ := congrArg (fun p : ℕ[X] => p.coeff 4) h
    norm_num [coeff_add, coeff_X_pow, coeff_one] at h₄
