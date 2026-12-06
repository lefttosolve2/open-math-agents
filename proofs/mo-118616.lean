import OMAStatements.S_mo_118616
import Mathlib

/-!
In an abelian group `g⁻¹ * x = x * g⁻¹`, so the left difference at `g` is the right difference
at `g⁻¹`, which is square-summable by hypothesis.
-/

theorem OMA.solution : type_of% @OMA.S_mo_118616.main := by
  intro G _ f h g
  have e : (fun x : G => ‖f (g⁻¹ * x) - f x‖ ^ 2) = fun x => ‖f (x * g⁻¹) - f x‖ ^ 2 := by
    funext x
    rw [mul_comm g⁻¹ x]
  rw [e]
  exact h g⁻¹
