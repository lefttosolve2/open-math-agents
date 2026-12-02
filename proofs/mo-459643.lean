import OMAStatements.S_mo_459643
import Mathlib

/-! Liouville's theorem: Liouville numbers are transcendental (`Liouville.transcendental`). -/

open OMA.S_mo_459643

theorem OMA.solution : type_of% @OMA.S_mo_459643.main := by
  intro x hx
  exact hx.transcendental
