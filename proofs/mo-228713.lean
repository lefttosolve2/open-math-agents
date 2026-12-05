import OMAStatements.S_mo_228713
import Mathlib

/-!
# Proof for mo-228713: Doubling-invariant functions over F₅

Uses `f (2 * x) = f x` at `x = 1, 2, 4` to chain `f 1 = f 2 = f 4 = f 3`, showing `f` is constant
on all nonzero elements of `ZMod 5`.
-/

/-- Proof of `OMA.S_mo_228713.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_228713.main := by
  intro f hf x hx
  have h2 : f 2 = f 1 := by
    rw [show (2 : ZMod 5) = 2 * 1 by decide]
    exact hf 1
  have h4 : f 4 = f 1 := by
    rw [show (4 : ZMod 5) = 2 * 2 by decide, hf 2, h2]
  have h3 : f 3 = f 1 := by
    rw [show (3 : ZMod 5) = 2 * 4 by decide, hf 4, h4]
  fin_cases x
  · exact False.elim (hx rfl)
  · rfl
  · exact h2
  · exact h3
  · exact h4
