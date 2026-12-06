import Mathlib

/-! # Algebraic theta-functions of level 2 on an elliptic curve
https://mathoverflow.net/questions/318960
-/
namespace OMA.S_mo_318960

variable {k : Type*} [Field k]

def legendre (l : k) : WeierstrassCurve.Affine k := ⟨0, -(1+l), 0, l, 0⟩

/-- The x-coordinate after adding the branch point (r,0), on the secant chart. -/
def translatedX (l r x y : k) : k := (legendre l).addX x r (y / (x-r))

/-- Evaluate a section in the basis (1,1/x) given in the question. -/
def sectionValue (v : k × k) (x : k) : k := v.1 + v.2 / x

/-- Weighted translation by a lift with multiplier f evaluated at the input point. -/
def weighted (l r x y f : k) (v : k × k) : k := f * sectionValue v (translatedX l r x y)

/-- The theta-group action on the dense chart away from the branch points. The
unit c allows all scalar multiples of each lift, including the central action. -/
theorem main : ∀ (k : Type*) [Field k] (l : k), (2:k) ≠ 0 → l ≠ 0 → l ≠ 1 →
    ∀ (c : kˣ) (a b x y : k), y^2 = x*(x-1)*(x-l) → x ≠ 0 → x ≠ 1 → x ≠ l →
    (c : k) * sectionValue (a,b) x = sectionValue ((c:k)*a,(c:k)*b) x ∧
    weighted l 0 x y ((c:k)/x) (a,b) = sectionValue ((c:k)*b/l,(c:k)*a) x ∧
    weighted l 1 x y ((c:k)*(x-l)/x) (a,b) =
      sectionValue ((c:k)*(a+b),(c:k)*(-l*a-b)) x ∧
    weighted l l x y ((c:k)*(x-1)/x) (a,b) =
      sectionValue ((c:k)*(a+b/l),(c:k)*(-a-b)) x := by sorry

end OMA.S_mo_318960
