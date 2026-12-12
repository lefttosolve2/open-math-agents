import OMAStatements.S_mse_414473
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_414473.main := by
  intro A _ f h
  obtain ⟨a⟩ := ‹Nonempty A›
  refine ⟨f a, fun x => ?_⟩
  have h1 := congrFun (h (fun _ => a)) x
  simpa using h1.symm
