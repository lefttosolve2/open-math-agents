import OMAStatements.S_mo_349265
import Mathlib

open OMA.S_mo_349265 in
theorem OMA.solution : type_of% @OMA.S_mo_349265.main := by
  refine ⟨fun i j => (![3, 4, 5] : Fin 3 → ℕ) i * (![5, 12, 13] : Fin 3 → ℕ) j, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; rfl
  · decide +kernel
  · simp
  · decide +kernel
  · decide +kernel
