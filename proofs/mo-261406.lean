import OMAStatements.S_mo_261406
import Mathlib

open OMA.S_mo_261406



theorem OMA.solution : type_of% @OMA.S_mo_261406.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k k' h
    have h2 := congrFun h 2
    simpa [root] using h2
  · intro k
    simp [pair, root]
  · intro k x y
    simp [reflect, pair, root]
    ring
  · intro k x
    ext i
    fin_cases i <;> simp [reflect, pair, root]
      <;> ring
