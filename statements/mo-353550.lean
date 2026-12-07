import Mathlib

/-!
# An irreducible ample divisor with smooth reduced image

Source: https://mathoverflow.net/questions/353550
Credit: @xstreck1
-/

namespace OMA.S_mo_353550

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable (k : Type) [Field k]

noncomputable abbrev base := Spec (CommRingCat.of k)

abbrev grading (n : ℕ) := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k

noncomputable local instance (n : ℕ) : GradedAlgebra (grading k n) :=
  MvPolynomial.gradedAlgebra

noncomputable def projectiveSpaceMap (n : ℕ) : Proj (grading k n) ⟶ base k :=
  Proj.toSpecZero (grading k n) ≫ Spec.map (CommRingCat.ofHom
    ((GradedRing.projZeroRingHom' (grading k n)).comp MvPolynomial.C))

def ProjectiveOver {X : Scheme} (p : X ⟶ base k) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ Proj (grading k n)),
    IsClosedImmersion i ∧ i ≫ projectiveSpaceMap k n = p

/-- On a smooth variety a prime divisor is ample iff some positive multiple is
a hyperplane section for a projective embedding. When the section has prime
support, it is a positive multiple of that prime divisor. Changing homogeneous
coordinates allows the hyperplane to be taken to be the first coordinate plane. -/
def AmplePrimeSupport {X : Scheme} (p : X ⟶ base k) (D : Set X) : Prop :=
  IsIrreducible D ∧ D ≠ Set.univ ∧
  ∃ (n : ℕ) (i : X ⟶ Proj (grading k n)),
    IsClosedImmersion i ∧ i ≫ projectiveSpaceMap k n = p ∧
    D = i ⁻¹' ((Proj.basicOpen (grading k n)
      (MvPolynomial.X (0 : Fin (n + 1)))) : Set (Proj (grading k n)))ᶜ

/-- The restriction to a dense open in the target is finite. -/
def GenericallyFinite {X Y : Scheme} (f : X ⟶ Y) : Prop :=
  IsDominant f ∧ ∃ U : Y.Opens, Dense (U : Set Y) ∧ IsFinite (pullback.snd f U.ι)

theorem main :
    ∀ (k : Type) [Field k] (X Y : Scheme.{0}) (x : X ⟶ base k) (y : Y ⟶ base k)
      (f : X ⟶ Y), f ≫ y = x →
    IsIntegral X → IsIntegral Y → Smooth x → Smooth y →
    ProjectiveOver k x → ProjectiveOver k y → IsProper f → GenericallyFinite f →
    ∃ (D : Set X) (T : Scheme) (i : T ⟶ Y),
      AmplePrimeSupport k x D ∧ IsClosedImmersion i ∧ IsReduced T ∧
      Set.range i = f '' D ∧ Smooth (i ≫ y) ∧
      topologicalKrullDim Y = topologicalKrullDim T + 1 := by
  sorry

end OMA.S_mo_353550
