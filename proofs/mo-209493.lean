import OMAStatements.S_mo_209493
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_209493.main := by
  dsimp
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro M
  have hs : ( (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ 2) = -1 := by
    decide
  rw [hs]
  simp
