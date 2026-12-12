import OMAStatements.S_mse_1185152
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1185152.main := by
  intro X _ A
  rw [dense_iff_closure_eq, interior_compl]
  constructor
  · intro h
    rw [h, Set.compl_univ]
  · intro h
    have := congrArg (fun s => sᶜ) h
    simpa using this
