import OMAStatements.S_mo_480250
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_480250.main := by
  rintro ⟨F, -, h⟩
  have := congrArg (Polynomial.eval 0) h
  simp at this
  nlinarith [sq_nonneg (F.eval 0)]
