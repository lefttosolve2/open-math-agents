import OMAStatements.S_mo_250330
import Mathlib

open OMA.S_mo_250330

theorem OMA.solution : type_of% @OMA.S_mo_250330.main := by
  constructor
  · intro t
    constructor
    · simp [Q₁]
    · constructor
      · simp [Q₂] <;> ring
      · simp [Q₃] <;> ring
  constructor
  · intro x y h
    simpa using congrArg (fun v : Fin 4 → ℂ => v 1) h
  · intro a b c h
    constructor
    · simpa [Q₁, Q₂, Q₃] using h ![0, 1, 0, 0]
    constructor
    · simpa [Q₁, Q₂, Q₃] using h ![1, 0, 0, 1]
    · simpa [Q₁, Q₂, Q₃] using h ![0, 0, 1, 0]
