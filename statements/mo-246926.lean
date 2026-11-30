import Mathlib

/-!
# Slice radii for rotations of the plane

MathOverflow question 246926 and answer 246929.
https://mathoverflow.net/questions/246926

At a nonzero point of the complex plane the circle action has trivial stabilizer,
so a slice must give an injective action map from the circle times the slice.
The normal direction is the real line spanned by the point. In this example
the norm of the center bounds the radius of a normal geodesic slice, and there
is no positive uniform radius at the nonzero points.
-/

namespace OMA.S_mo_246926

def normalDisk (x : ℂ) (r : ℝ) : Set ℂ :=
  {z | (∃ t : ℝ, t • x = z) ∧ dist z x < r}

def orbitMap (x : ℂ) (r : ℝ) : Circle × normalDisk x r → ℂ :=
  fun p => (p.1 : ℂ) * p.2.val

theorem main :
    (∀ (x : ℂ) (r : ℝ), x ≠ 0 → Function.Injective (orbitMap x r) → r ≤ ‖x‖) ∧
    (∀ r : ℝ, 0 < r → ∃ x : ℂ, x ≠ 0 ∧ ¬ Function.Injective (orbitMap x r)) := by
  sorry

end OMA.S_mo_246926
