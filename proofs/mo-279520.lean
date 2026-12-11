import OMAStatements.S_mo_279520

open Polynomial OMA.S_mo_279520 in
theorem OMA.solution : type_of% @OMA.S_mo_279520.main := by
  refine ⟨?_, ?_, ?_, fun h => by simpa [P₁, P₂] using congrArg (eval 0) h⟩ <;>
    simp [P₁, P₂, P₃, P₄] <;> ring
