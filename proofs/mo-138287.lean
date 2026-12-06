import OMAStatements.S_mo_138287
import Mathlib.Tactic

/-!
# Proof for MO 138287 (A three-step weighted sequence on the two-vertex graph)

Exhausting all Boolean triples `(u, v, w)` with `u ≠ v` and `v ≠ w` leaves only
`(true, false, true)` with weight `2a + b` and `(false, true, false)` with weight `a + 2b`.
-/

/-- Proves `OMA.S_mo_138287.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_138287.main := by
  intro a b u v w huv hvw
  cases u <;> cases v <;> cases w <;>
    simp_all [OMA.S_mo_138287.weight]
  · right; linarith
  · left; linarith
