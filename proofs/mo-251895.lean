import OMAStatements.S_mo_251895
import Mathlib

/-!
Take the constant functions 0 and 1. They differ at 0, both have derivative 0
everywhere, so both integrands vanish and the integrals are 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_251895.main := by
  refine ⟨fun _ => 0, fun _ => 1, fun h => zero_ne_one (congrFun h 0),
    fun x => ⟨deriv_const x 0, deriv_const x 1⟩, fun v => ?_⟩
  simp
