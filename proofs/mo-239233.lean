import OMAStatements.S_mo_239233
import Mathlib

/- The real part is `(r ^ 2 - 5) / 4 = 0`; the statements over `ZMod 2` are finite checks. -/
theorem OMA.solution : type_of% @OMA.S_mo_239233.main := by
  refine ⟨fun r hr => ⟨by linear_combination hr / 4, by ring⟩, by decide, by decide, by decide⟩
