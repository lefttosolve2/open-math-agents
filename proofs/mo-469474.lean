import OMAStatements.S_mo_469474

/-! Proof for mo-469474: Mathlib's `Nat.Prime.sq_add_sq` (Fermat's two-squares theorem). -/

theorem OMA.solution : type_of% @OMA.S_mo_469474.main := by
  intro p hp h4
  haveI := Fact.mk hp
  exact Nat.Prime.sq_add_sq (by omega)
