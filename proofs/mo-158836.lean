import OMAStatements.S_mo_158836
import Mathlib.Tactic

/-!
# Proof for MO 158836 (The degree-one trace case)

The algebra trace `Algebra.trace (ZMod p) (ZMod p)` is the identity map, so
`Algebra.trace (ZMod p) (ZMod p) x = 0` holds if and only if `x = 0`.
-/

/-- Proves `OMA.S_mo_158836.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_158836.main := by
  intro p k hp hk x
  constructor
  · rintro ⟨hx, _⟩
    simpa using hx
  · rintro rfl
    simp [hk.ne']
