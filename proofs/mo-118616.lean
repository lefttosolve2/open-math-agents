import OMAStatements.S_mo_118616
import Mathlib.Tactic

/-!
# Proof for MO 118616 (Left and right cocycles on an abelian group)

In a commutative group `G`, substituting `x ↦ g * x` along the bijection `Equiv.mulLeft g`
transforms `‖f (g⁻¹ * x) - f x‖^2` into `‖f x - f (x * g)‖^2 = ‖f (x * g) - f x‖^2`,
preserving summability.
-/

/-- Proves `OMA.S_mo_118616.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_118616.main := by
  intro G _ f hright g
  rw [← (Equiv.mulLeft g).summable_iff]
  have heq : ((fun x : G => ‖f (g⁻¹ * x) - f x‖ ^ 2) ∘ Equiv.mulLeft g) =
      fun x : G => ‖f (x * g) - f x‖ ^ 2 := by
    ext x
    change ‖f (g⁻¹ * (g * x)) - f (g * x)‖ ^ 2 = ‖f (x * g) - f x‖ ^ 2
    rw [inv_mul_cancel_left, mul_comm g x, norm_sub_rev]
  rw [heq]
  exact hright g
