import OMAStatements.S_mse_2359408
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2359408.main := by
  constructor
  · intro a b h
    have h1 := congrArg Prod.fst h
    simpa using h1
  · intro hs
    obtain ⟨x, hx⟩ := hs (0, 0)
    have h1 := congrArg Prod.fst hx
    have h2 := congrArg Prod.snd hx
    simp at h1 h2
    linarith
