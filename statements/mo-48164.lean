import Mathlib

/-!
# A branched double cover with no lift of conjugation

https://mathoverflow.net/questions/48164

The answer gives elliptic double covers of the real projective line as
counterexamples. Here the cover is the x-coordinate on the smooth projective
model of y² = x³ + i, and the point at infinity maps to infinity. Even an
involution on its complex points cannot lift conjugation on the base.
-/

namespace OMA.S_mo_48164

open WeierstrassCurve

def curve : WeierstrassCurve ℂ := ⟨0, 0, 0, 0, Complex.I⟩

def projection : curve.toAffine.Point → Option ℂ
  | .zero => none
  | .some x _ _ => some x

def conjugation : Option ℂ → Option ℂ := Option.map star

theorem main :
    curve.IsElliptic ∧
      ¬ ∃ lift : curve.toAffine.Point → curve.toAffine.Point,
        Function.Involutive lift ∧
          ∀ p, projection (lift p) = conjugation (projection p) := by
  sorry

end OMA.S_mo_48164
