import Mathlib
/-! # Nonclassical polynomials, circles, and groups
https://mathoverflow.net/questions/226227 -/
namespace OMA.S_mo_226227
/-- Recursive vanishing of all differences of order one more than the degree. -/
def DegreeLE {A : Type*} [AddCommGroup A] : ℕ → (ZMod 2 → A) → Prop
  | 0, f => ∀ h x, f (x + h) - f x = 0
  | d+1, f => ∀ h, DegreeLE d (fun x => f (x + h) - f x)
/-- On the binary line the range group enters precisely through its power-of-two torsion. -/
theorem main : ∀ (A : Type*) [AddCommGroup A] (d : ℕ) (f : ZMod 2 → A),
    DegreeLE d f ↔ (2 ^ d : ℕ) • (f 1 - f 0) = 0 := by sorry
end OMA.S_mo_226227
