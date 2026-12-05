import OMAStatements.S_mo_334521
import Mathlib

/-!
Since y * x + l * y = y * (x + l) + 0 * y, the integral osc f l x equals osc f 0 (x + l).
The L¹ norm is then unchanged by translation invariance of Lebesgue measure.
-/

theorem OMA.solution : type_of% @OMA.S_mo_334521.main := by
  intro f l
  have h : ∀ x, OMA.S_mo_334521.osc f l x = OMA.S_mo_334521.osc f 0 (x + l) := fun x => by
    unfold OMA.S_mo_334521.osc
    congr 1
    funext y
    rw [show y * (x + l) + 0 * y = y * x + l * y by ring]
  have h2 : (fun x => ‖OMA.S_mo_334521.osc f l x‖) =
      fun x => ‖OMA.S_mo_334521.osc f 0 (x + l)‖ := funext fun x => by rw [h x]
  rw [h2]
  exact MeasureTheory.integral_add_right_eq_self (fun x => ‖OMA.S_mo_334521.osc f 0 x‖) l
