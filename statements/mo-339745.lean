import Mathlib

/-!
# Two preimages under the sphere projection

For the standard projection from the unit two-sphere to the plane, every
point of the open unit disk has the two distinct preimages with heights z and
−z. This supplies the requested open set for this particular map, not for
arbitrary continuous maps.

Source: https://mathoverflow.net/questions/339745
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_339745

theorem main : ∀ x y : ℝ, x^2 + y^2 < 1 →
  ∃ z : ℝ, 0 < z ∧ x^2 + y^2 + z^2 = 1 ∧
    x^2 + y^2 + (-z)^2 = 1 ∧ z ≠ -z := by sorry

end OMA.S_mo_339745