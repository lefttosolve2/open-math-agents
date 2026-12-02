import OMAStatements.S_mo_488268
import Mathlib

/-!
The Jordan-von Neumann theorem of Mathlib: the parallelogram identity is the class `InnerProductSpaceable`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_488268.main := by
  intro E _ _ h
  have : InnerProductSpaceable E := ⟨h⟩
  exact nonempty_innerProductSpace ℝ E
