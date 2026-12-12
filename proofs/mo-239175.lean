import OMAStatements.S_mo_239175

open OMA.S_mo_239175
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_239175.main := by
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  · intro h
    have h' := congrArg (fun p : ℕ[X] => p.eval 1) h
    norm_num at h'
