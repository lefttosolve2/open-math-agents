import Mathlib
/-! # Dimension of highest discriminants of a morphism
https://mathoverflow.net/questions/368831

We exhibit a map of affine three-spaces as a composite of standard finite flat
branched double covers and a polynomial shear. Squaring one coordinate is the
monic quadratic cover (free with basis 1,t); the shear is a polynomial isomorphism.
The minimum-rank locus maps to a singleton although its tangent rank is positive.
-/
namespace OMA.S_mo_368831
abbrev V := ℂ × ℂ × ℂ
def coverY (p : V) : V := (p.1,p.2.1^2,p.2.2)
def coverZ (p : V) : V := (p.1,p.2.1,p.2.2^2)
def shear (a : ℂ) (p : V) : V := (p.1,p.2.1,p.2.2+a*p.1*p.2.1)
noncomputable def rk (f : V → V) (p : V) := Module.finrank ℂ (LinearMap.range (fderiv ℂ f p).toLinearMap)
theorem main : ∃ (a : ℂ) (f : V → V), f = coverY ∘ shear a ∘ coverZ ∧ IsProperMap f ∧ 0 < rk f 0 ∧ (∀ p, rk f 0 ≤ rk f p) ∧ f '' {p | rk f p = rk f 0} = {0} := by sorry
end OMA.S_mo_368831
