import OMAStatements.S_mo_458321
import Mathlib

/-!
# One bisection step halves the search interval

Linear arithmetic: the query compares `x` with the midpoint `(lo + hi) / 2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_458321.main := by
  intro x lo hi h1 h2
  constructor
  · intro h
    exact ⟨by linarith, h2, by ring⟩
  · intro h
    have h' := not_le.mp h
    exact ⟨h1, by linarith, by ring⟩
