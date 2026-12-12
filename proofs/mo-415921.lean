import OMAStatements.S_mo_415921
import Mathlib

/-! Proof. Both equalities are polynomial identities in `ℤ[X]`, checked by expanding (`ring`). -/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_415921.main := by
  simp only
  constructor <;> ring
