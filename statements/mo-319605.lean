import Mathlib

/-!
# Making explicit the local structure theorem of étale maps in a very simple case

Source: https://mathoverflow.net/questions/319605
Credit: @bufoproover

Let R be a commutative ring with identity and let f = aX³ + bX² + cX + d
be a nonmonic cubic, so a is neither zero nor one. Write S = R[X]/(f)
and let x be the class of X. Suppose the image of the formal derivative
of f is a unit in S. Give explicit standard étale charts for S over R.

A solution gives finitely many elements s of S generating the unit ideal.
For each s it gives a monic polynomial h and a polynomial g in R[Y], with
the image of the formal derivative of h a unit in (R[Y]/(h))[1/g], and
an R-algebra isomorphism from this ring to S[1/s]. To specify the
isomorphism explicitly, give the images of y and x under the isomorphism
and its inverse, respectively, where y is the class of Y. Localization
away from an element inverts all its nonnegative powers, so a chart
with an empty principal open is allowed.

The formulas below give one finite family, not a prescribed number of
charts for every solution. The first chart uses s = a, h = Y³ + bY² +
acY + a²d, and g = a. Its substitutions are y ↦ ax and x ↦ y/a.
The other two charts are indexed by t = 0 and t = 1 in R. Write B, C, D
for the coefficients of U², U, and 1 in f(U + t), respectively, and
put p(X) = a(X − t)² + B(X − t) + C. Use s = p(x),
h = Y³ − CY² + BDY − aD², and g = Y. The substitutions are
y ↦ p(x) and x ↦ (ty − D)/y. The equalities specifying the inverse
substitutions are written after multiplication by the inverted denominator.
-/

namespace OMA.S_mo_319605

open Polynomial

def Chart {R : Type*} [CommRing R] (f : Polynomial R)
    (s : AdjoinRoot f) (h g p q : Polynomial R) : Prop :=
  let k := AdjoinRoot.mk h g
  let L := Localization.Away s
  let M := Localization.Away k
  let i := algebraMap (AdjoinRoot f) L
  let j := algebraMap (AdjoinRoot h) M
  h.Monic ∧ IsUnit (j (AdjoinRoot.mk h (Polynomial.derivative h))) ∧
    ∃ e : M ≃+* L,
      (∀ r : R, e (j (algebraMap R (AdjoinRoot h) r)) =
        i (algebraMap R (AdjoinRoot f) r)) ∧
      e (j (AdjoinRoot.root h)) = i (AdjoinRoot.mk f p) ∧
      e.symm (i (AdjoinRoot.root f)) * j k = j (AdjoinRoot.mk h q)

noncomputable def chartCoordinate {R : Type*} [CommRing R]
    (a b c t : R) : Polynomial R :=
  C a * (X - C t) ^ 2 + C (b + 3 * a * t) * (X - C t) +
    C (c + 2 * b * t + 3 * a * t ^ 2)

theorem main :
    ∀ (R : Type*) [CommRing R] (a b c d : R),
      a ≠ 0 → a ≠ 1 →
      let f : Polynomial R := C a * X ^ 3 + C b * X ^ 2 + C c * X + C d
      IsUnit (AdjoinRoot.mk f (Polynomial.derivative f)) →
      let s := AdjoinRoot.mk f (C a)
      let s₀ := AdjoinRoot.mk f (chartCoordinate a b c 0)
      let s₁ := AdjoinRoot.mk f (chartCoordinate a b c 1)
      Ideal.span ({s, s₀, s₁} : Set (AdjoinRoot f)) = ⊤ ∧
        Chart f s
          (X ^ 3 + C b * X ^ 2 + C (a * c) * X + C (a ^ 2 * d))
          (C a) (C a * X) X ∧
        (∀ t : R, (t = 0 ∨ t = 1) →
          let bt := b + 3 * a * t
          let ct := c + 2 * b * t + 3 * a * t ^ 2
          let dt := a * t ^ 3 + b * t ^ 2 + c * t + d
          let p := chartCoordinate a b c t
          Chart f (AdjoinRoot.mk f p)
            (X ^ 3 - C ct * X ^ 2 + C (bt * dt) * X - C (a * dt ^ 2))
            X p (C t * X - C dt)) := by
  sorry

end OMA.S_mo_319605
