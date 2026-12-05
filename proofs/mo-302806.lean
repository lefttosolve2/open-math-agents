import OMAStatements.S_mo_302806
import Mathlib

/-!
The first identity is (cosh² t - sinh² t)(x² - y²) = x² - y², using cosh² - sinh² = 1.
The other two follow from the addition formulas for cosh and sinh and ring.
-/

theorem OMA.solution : type_of% @OMA.S_mo_302806.main := by
  intro t s x y
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (x ^ 2 - y ^ 2) * Real.cosh_sq_sub_sinh_sq t
  · rw [Real.cosh_add, Real.sinh_add]
    ring
  · rw [Real.cosh_add, Real.sinh_add]
    ring
