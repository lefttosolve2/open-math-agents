import OMAStatements.S_mo_279520
open Polynomial OMA.S_mo_279520 in
theorem OMA.solution : type_of% @OMA.S_mo_279520.main := by
  simp [P₁, P₂, P₃, P₄]
  exact ⟨by ring, by ring, by ring, fun h => by simpa using congrArg (eval 0) h⟩
