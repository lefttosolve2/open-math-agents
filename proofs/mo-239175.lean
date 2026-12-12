import OMAStatements.S_mo_239175

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_239175.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ring
  · ring
  · ring
  · intro h
    have h2 := congrArg (fun p : ℕ[X] => p.eval 2) h
    norm_num at h2
