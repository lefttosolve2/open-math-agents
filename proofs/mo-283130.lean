import OMAStatements.S_mo_283130
import Mathlib

open scoped TensorProduct Matrix
open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_283130.main := by
  constructor
  · intro K V W hK hV hW hMV hMW f n
    constructor
    · intro v v'
      rfl
    · intro vs
      simp
  · intro K V W hK hV hW hMV hMW m n b c
    constructor
    · intro A
      refine ⟨Matrix.toLin b c A, LinearMap.toMatrix_toLin b c A, ?_⟩
      intro g hg
      aesop
    · intro f
      exact LinearMap.toMatrix_transpose f
