import OMAStatements.S_mo_85443
import Mathlib.Tactic

/-!
# Proof for MO 85443 (Kernel of the tetrahedron boundary matrix over F₂)

Since `Fin 4 → ZMod 2` is finite, both directions hold directly by kernel `decide`.
-/

/-- Proves `OMA.S_mo_85443.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_85443.main := by
  decide
