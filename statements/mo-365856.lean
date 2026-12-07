import Mathlib

/-!
# Integrality of a fibre product of projective birational morphisms

Source: https://mathoverflow.net/questions/365856
Credit: @xstreck1
-/

namespace OMA.S_mo_365856

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable abbrev base := Spec (CommRingCat.of ℂ)


abbrev grading (n : ℕ) := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ

noncomputable local instance (n : ℕ) : GradedAlgebra (grading n) :=
  MvPolynomial.gradedAlgebra

/-- The projective n-space of homogeneous coordinates over the complex numbers. -/
noncomputable def projectiveSpaceMap (n : ℕ) : Proj (grading n) ⟶ base :=
  Proj.toSpecZero (grading n) ≫ Spec.map (CommRingCat.ofHom
    ((GradedRing.projZeroRingHom' (grading n)).comp MvPolynomial.C))

def ProjectiveOverComplex {X : Scheme} (p : X ⟶ base) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ Proj (grading n)),
    IsClosedImmersion i ∧ i ≫ projectiveSpaceMap n = p

/-- Zariski local triviality with fibre projective n-space. -/
def ProjectiveBundle {T W : Scheme} (h : T ⟶ W) (w : W ⟶ base) (n : ℕ) : Prop :=
  ∀ x : W, ∃ V : W.Opens, x ∈ V ∧
    ∃ e : pullback h V.ι ≅ pullback (projectiveSpaceMap n) (V.ι ≫ w),
      e.hom ≫ pullback.snd _ _ = pullback.snd h V.ι

/-- For complex projective varieties, maps between them over the base are projective
by their closed graphs. The isomorphisms on the dense open give birationality.
For a nonempty closed subset of an integral variety, codimension is the
difference between the ambient dimension and the dimension of that subset. -/
theorem main :
    ∀ (X Y Z : Scheme.{0}) (x : X ⟶ base) (y : Y ⟶ base) (z : Z ⟶ base)
      (f : X ⟶ Z) (g : Y ⟶ Z),
    IsIntegral X → IsIntegral Y → IsIntegral Z →
    ProjectiveOverComplex x → ProjectiveOverComplex y → ProjectiveOverComplex z →
    f ≫ z = x → g ≫ z = y →
    ∀ (U : Z.Opens), Dense (U : Set Z) →
    IsIso (pullback.snd f U.ι) → IsIso (pullback.snd g U.ι) →
    ∀ (W : Scheme) (i : W ⟶ Z), IsReduced W → IsClosedImmersion i →
    Set.range i = (U : Set Z)ᶜ → Nonempty W →
    ∀ m n : ℕ, ProjectiveBundle (pullback.snd f i) (i ≫ z) m →
      ProjectiveBundle (pullback.snd g i) (i ≫ z) n →
      topologicalKrullDim Z = topologicalKrullDim W + ((1 + m + n : ℕ) : WithBot ℕ∞) →
      IsIntegral (pullback f g) := by
  sorry

end OMA.S_mo_365856
