import Mathlib

/-!
# Do discrete valuation rings correspond to local rings of points in fibre?

Source: https://mathoverflow.net/questions/207392
Credit: @bufoproover

Let `C` and `C'` be projective curves and let `φ : C ⟶ C'` be a surjective
morphism. Let `Q` be a smooth closed point of `C'` such that every point of
the fibre over `Q` is smooth on `C`. The stalk at `Q` and the stalks at
points over `Q` are discrete valuation rings. Is every discrete valuation
subring of `k(C)` containing the image of the stalk at `Q` the image of
the stalk at some point over `Q`? If not, give a counterexample and a
sufficient additional hypothesis.

The curves are integral schemes of Krull dimension one over a common
field `k`, and `φ` is over `k`. Projectivity means admitting a closed
immersion over `k` into projective `n`-space for some `n : ℕ`, with
homogeneous coordinates indexed by `Fin (n + 1)`. Smoothness is over `k`;
a smooth point has an open neighbourhood smooth over `k`. The fibre
consists of the scheme points `P` with `φ(P) = Q`. Closed points need
not be `k`-rational.

Containment and equality are those of subrings of `k(C)`. The image of
the stalk at `Q` is computed by pulling back to the stalk at any point
over `Q` and then mapping to the generic stalk of `C`. A solution for
a given subring is a closed point over `Q` whose stalk has that subring
as its image in `k(C)`.

The first conjunct asserts the existence of a counterexample for
arbitrary discrete valuation subrings, with no fraction field
restriction. The second conjunct gives the sufficient additional
hypothesis: the inclusion of the subring into `k(C)` makes `k(C)` its
fraction field.
-/

namespace OMA.S_mo_207392

open AlgebraicGeometry CategoryTheory

open scoped DirectSum in
noncomputable def IsProjectiveCurveOver {k : Type*} [Field k] {X : Scheme}
    (a : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  topologicalKrullDim (↥X) = 1 ∧
    ∃ n : ℕ,
      let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
      letI : GradedRing A := by
        change GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
        apply MvPolynomial.gradedAlgebra
      ∃ i : X ⟶ Proj A,
        IsClosedImmersion i ∧
          i ≫ Proj.toSpecZero A ≫
            Spec.map (CommRingCat.ofHom (algebraMap k (↥(A 0)))) = a

def SmoothAtPoint {X S : Scheme} (a : X ⟶ S) (p : X) : Prop :=
  ∃ U : X.Opens, p ∈ U ∧ Smooth (U.ι ≫ a)

def ProjectiveFibreHypotheses {k : Type*} [Field k] {X Y : Scheme}
    (a : X ⟶ Spec (CommRingCat.of k)) (b : Y ⟶ Spec (CommRingCat.of k))
    (f : X ⟶ Y) (q : Y) : Prop :=
  IsProjectiveCurveOver a ∧ IsProjectiveCurveOver b ∧ f ≫ b = a ∧
    IsClosed ({q} : Set Y) ∧ SmoothAtPoint b q ∧
    (∀ p : X, f.base p = q → SmoothAtPoint a p)

noncomputable def targetStalkImage {X Y : Scheme} [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Y) (hf : AlgebraicGeometry.Surjective f) (q : Y) :
    Subring (↥X.functionField) :=
  let p : X := Classical.choose (hf.surj q)
  let hp : f.base p = q := Classical.choose_spec (hf.surj q)
  let j : Y.presheaf.stalk q ⟶ X.presheaf.stalk p :=
    eqToHom (congrArg (fun y : Y => Y.presheaf.stalk y) hp.symm) ≫ f.stalkMap p
  ((algebraMap (↥(X.presheaf.stalk p)) (↥X.functionField)).comp j.hom).range

def IsFibreStalkImage {X Y : Scheme} [AlgebraicGeometry.IsIntegral X]
    (f : X ⟶ Y) (q : Y) (R : Subring (↥X.functionField)) : Prop :=
  ∃ p : X, f.base p = q ∧ IsClosed ({p} : Set X) ∧
    R = (algebraMap (↥(X.presheaf.stalk p)) (↥X.functionField)).range

theorem main :
    (∃ (k : Type*) (hk : Field k),
      letI : Field k := hk
      ∃ (C C' : Scheme) (hC : AlgebraicGeometry.IsIntegral C)
        (hC' : AlgebraicGeometry.IsIntegral C'),
        letI : AlgebraicGeometry.IsIntegral C := hC
        letI : AlgebraicGeometry.IsIntegral C' := hC'
        ∃ (a : C ⟶ Spec (CommRingCat.of k)) (a' : C' ⟶ Spec (CommRingCat.of k))
          (φ : C ⟶ C') (hφ : AlgebraicGeometry.Surjective φ) (Q : C')
          (R : Subring (↥C.functionField)),
          ProjectiveFibreHypotheses a a' φ Q ∧
            IsDiscreteValuationRing (↥R) ∧ targetStalkImage φ hφ Q ≤ R ∧
            ¬ IsFibreStalkImage φ Q R) ∧
    (∀ (k : Type*) [Field k] (C C' : Scheme)
      [AlgebraicGeometry.IsIntegral C] [AlgebraicGeometry.IsIntegral C']
      (a : C ⟶ Spec (CommRingCat.of k)) (a' : C' ⟶ Spec (CommRingCat.of k))
      (φ : C ⟶ C') (hφ : AlgebraicGeometry.Surjective φ) (Q : C'),
      ProjectiveFibreHypotheses a a' φ Q →
      ∀ R : Subring (↥C.functionField),
        letI : Algebra (↥R) (↥C.functionField) := R.subtype.toAlgebra
        IsDiscreteValuationRing (↥R) →
        targetStalkImage φ hφ Q ≤ R →
        IsFractionRing (↥R) (↥C.functionField) →
        IsFibreStalkImage φ Q R) := by
  sorry

end OMA.S_mo_207392
