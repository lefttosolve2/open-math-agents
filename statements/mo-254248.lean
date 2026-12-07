import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Relative compactifications of C*-bundles

Source: https://mathoverflow.net/questions/254248 (Yuri Zarhin, 2016-11-08; CC BY-SA).

Let `f : X → Y` be a regular map of smooth complex irreducible algebraic varieties such that
every fiber of `f` is isomorphic to `ℂ*` (the affine line with one puncture) and `(X, f, Y)`
is a Zariski-locally-trivial fiber bundle. Does there exist a rank-two algebraic vector bundle
`E` on `Y` such that `X` is biregular to the complement of two sections in the
projectivization `ℙ(E)` of `E`?

Conventions: Complex algebraic varieties are schemes over `Spec ℂ`; a smooth complex
irreducible algebraic variety is an integral scheme whose structure morphism to `Spec ℂ` is
separated, of finite type, and smooth. The punctured affine line is `ℂ* = Spec ℂ[T, T⁻¹]`.
A rank-two algebraic vector bundle on `Y` is a sheaf of `𝒪_Y`-modules locally isomorphic to
`𝒪_U²`, and its projectivization `π : ℙ(E) → Y` is the relative `Proj` of `Sym(E)` glued from
local charts `Proj(Γ(Y, U)[X₀, X₁])` along the graded transition morphisms of `E`. A section
is a regular morphism `s : Y ⟶ ℙ(E)` with `s ≫ π = 𝟙 Y`, and the complement of two sections is
equipped with its open subscheme structure in `ℙ(E)`.
-/

namespace OMA.S_mo_254248

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace

/-- The base scheme `Spec ℂ`. -/
noncomputable abbrev baseC : Scheme.{0} :=
  Spec (.of ℂ)

/-- The complex punctured affine line `ℂ* = Spec ℂ[T, T⁻¹]`. -/
noncomputable abbrev puncturedLineC : Scheme.{0} :=
  Spec (.of (LaurentPolynomial ℂ))

/-- Structure morphism `ℂ* ⟶ Spec ℂ`. -/
noncomputable def puncturedLineToC : puncturedLineC ⟶ baseC :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (LaurentPolynomial ℂ)))

/-- A smooth complex irreducible algebraic variety: an integral scheme whose structure
morphism to `Spec ℂ` is separated, of finite type, and smooth. -/
def IsSmoothComplexVariety {X : Scheme.{0}} (pX : X ⟶ baseC) : Prop :=
  IsIntegral X ∧ IsSeparated pX ∧ LocallyOfFiniteType pX ∧ QuasiCompact pX ∧ Smooth pX

/-- `(X, f, Y)` is a Zariski-locally-trivial fiber bundle over `Y` with fiber `ℂ*`: every
point `y ∈ Y` admits a Zariski open neighborhood `U` and a `U`-scheme isomorphism between
`f⁻¹(U)` and `U ×_{Spec ℂ} ℂ*`. -/
def IsZariskiLocallyTrivialCStarBundle {X Y : Scheme.{0}}
    (pY : Y ⟶ baseC) (f : X ⟶ Y) : Prop :=
  ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
    ∃ e : (f ⁻¹ᵁ U).toScheme ≅ pullback (U.ι ≫ pY) puncturedLineToC,
      e.hom ≫ pullback.fst (U.ι ≫ pY) puncturedLineToC =
        f.resLE U (f ⁻¹ᵁ U) le_rfl

/-- A sheaf of `𝒪_Y`-modules is locally free of rank `r` (an algebraic vector bundle of
rank `r` on `Y`). -/
def IsLocallyFreeOfRank {Y : Scheme.{0}} (r : ℕ) (E : Y.Modules) : Prop :=
  ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
    Nonempty (E.restrict U.ι ≅
      SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin r))

/-- Standard `ℕ`-grading by total degree on `R[X₀, X₁] = MvPolynomial (Fin 2) R`. -/
noncomputable abbrev polyTwoGrading (R : Type) [CommRing R] :
    ℕ → Submodule R (MvPolynomial (Fin 2) R) :=
  MvPolynomial.homogeneousSubmodule (Fin 2) R

/-- The projective line `ℙ¹_R = Proj R[X₀, X₁]` over a commutative ring `R`. -/
noncomputable abbrev projLine (R : Type) [CommRing R] : Scheme.{0} :=
  letI : GradedAlgebra (polyTwoGrading R) := MvPolynomial.gradedAlgebra
  Proj (polyTwoGrading R)

/-- Canonical structure projection `ℙ¹_R = Proj R[X₀, X₁] ⟶ Spec R`. -/
noncomputable def projLineToSpec (R : Type) [CommRing R] :
    projLine R ⟶ Spec (.of R) :=
  letI : GradedAlgebra (polyTwoGrading R) := MvPolynomial.gradedAlgebra
  Proj.toSpecZero (polyTwoGrading R) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (polyTwoGrading R 0)))

/-- `φ` is the graded ring homomorphism `R[X₀, X₁] →+*ᵍ S[X₀, X₁]` extending `ρ : R →+* S`
and acting linearly on degree-`1` generators via `X_a ↦ ∑_b M_{a,b} X_b`. -/
def IsGradedSemilinearMap {R S : Type} [CommRing R] [CommRing S]
    (ρ : R →+* S) (M : Matrix (Fin 2) (Fin 2) S)
    (φ : polyTwoGrading R →+*ᵍ polyTwoGrading S) : Prop :=
  (∀ r : R, φ (MvPolynomial.C r) = MvPolynomial.C (ρ r)) ∧
  (∀ a : Fin 2, φ (MvPolynomial.X a) =
    ∑ b : Fin 2, MvPolynomial.C (M a b) * MvPolynomial.X b)

/-- `ψ : ℙ¹_S ⟶ ℙ¹_R` is the morphism induced via `Proj.map` by the graded semilinear map
attached to `(ρ, M)`. -/
def IsProjSemilinearMap {R S : Type} [CommRing R] [CommRing S]
    (ρ : R →+* S) (M : Matrix (Fin 2) (Fin 2) S)
    (ψ : projLine S ⟶ projLine R) : Prop :=
  letI : GradedAlgebra (polyTwoGrading R) := MvPolynomial.gradedAlgebra
  letI : GradedAlgebra (polyTwoGrading S) := MvPolynomial.gradedAlgebra
  ∃ (φ : polyTwoGrading R →+*ᵍ polyTwoGrading S)
    (hφ : HomogeneousIdeal.irrelevant (polyTwoGrading S) ≤
      (HomogeneousIdeal.irrelevant (polyTwoGrading R)).map φ),
    IsGradedSemilinearMap ρ M φ ∧ ψ = Proj.map φ hφ

/-- Restriction to `W` of the `a`-th basis section of a local trivialization
`α : E|_{U} ≅ 𝒪_U²`. -/
noncomputable def restrictedFrameSection {Y : Scheme.{0}} {E : Y.Modules}
    {U W : Y.Opens}
    (α : E.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin 2))
    (hWU : W ≤ U.ι ''ᵁ ⊤) (a : Fin 2) : Γ(E, W) :=
  E.val.presheaf.map (homOfLE hWU).op
    ((E.restrictAppIso U.ι ⊤).hom
      ((Scheme.Modules.Hom.app (SheafOfModules.ιFree a ≫ α.inv) ⊤)
        (1 : Γ(U.toScheme, ⊤))))

/-- `M ∈ Mat₂(Γ(Y, W))` is the transition matrix expressing the frame of `αj` in terms of the
frame of `αi` on an open `W ≤ U_i ⊓ U_j`. -/
def IsTransitionMatrix {Y : Scheme.{0}} {E : Y.Modules} {Ui Uj W : Y.Opens}
    (αi : E.restrict Ui.ι ≅ SheafOfModules.free (R := Ui.toScheme.ringCatSheaf) (Fin 2))
    (αj : E.restrict Uj.ι ≅ SheafOfModules.free (R := Uj.toScheme.ringCatSheaf) (Fin 2))
    (hWi : W ≤ Ui.ι ''ᵁ ⊤) (hWj : W ≤ Uj.ι ''ᵁ ⊤)
    (M : Matrix (Fin 2) (Fin 2) Γ(Y, W)) : Prop :=
  ∀ a : Fin 2,
    restrictedFrameSection αj hWj a =
      ∑ b : Fin 2, M a b • restrictedFrameSection αi hWi b

/-- A morphism `π : P ⟶ Y` is the projectivization `ℙ(E) = Proj_Y(Sym(E))` of a rank-two
vector bundle `E` on `Y`: `Y` admits an affine Zariski open cover `{U_i}` carrying local
trivializations `α_i : E|_{U_i} ≅ 𝒪_{U_i}²` and `U_i`-scheme isomorphisms
`θ_i : π⁻¹(U_i) ≅ Proj(Γ(Y, U_i)[X₀, X₁])` whose overlaps on every affine open
`W ≤ U_i ⊓ U_j` glue via the graded linear transition matrices of `E`. -/
def IsProjectivization {Y P : Scheme.{0}} (E : Y.Modules) (π : P ⟶ Y) : Prop :=
  ∃ (ι : Type) (U : ι → Y.Opens)
    (α : ∀ i : ι, E.restrict (U i).ι ≅
      SheafOfModules.free (R := (U i).toScheme.ringCatSheaf) (Fin 2))
    (θ : ∀ i : ι, (π ⁻¹ᵁ U i).toScheme ≅ projLine Γ(Y, U i)),
    (∀ i : ι, IsAffineOpen (U i)) ∧
    ⨆ i : ι, U i = ⊤ ∧
    (∀ i : ι, (θ i).hom ≫ projLineToSpec Γ(Y, U i) =
      π.resLE (U i) (π ⁻¹ᵁ U i) le_rfl ≫ (U i).toScheme.toSpecΓ ≫
        Spec.map (U i).topIso.inv) ∧
    (∀ (i j : ι) (W : Y.Opens), IsAffineOpen W →
      ∀ (hWi : W ≤ U i) (hWj : W ≤ U j)
        (hWi' : W ≤ (U i).ι ''ᵁ ⊤) (hWj' : W ≤ (U j).ι ''ᵁ ⊤)
        (M : Matrix (Fin 2) (Fin 2) Γ(Y, W)),
        IsTransitionMatrix (α i) (α j) hWi' hWj' M →
        ∃ (ψi : projLine Γ(Y, W) ⟶ projLine Γ(Y, U i))
          (ψj : projLine Γ(Y, W) ⟶ projLine Γ(Y, U j)),
          IsProjSemilinearMap (Y.presheaf.map (homOfLE hWi).op).hom 1 ψi ∧
          IsProjSemilinearMap (Y.presheaf.map (homOfLE hWj).op).hom M ψj ∧
          ψi ≫ (θ i).inv ≫ (π ⁻¹ᵁ U i).ι = ψj ≫ (θ j).inv ≫ (π ⁻¹ᵁ U j).ι)

theorem main :
    ∀ (X Y : Scheme.{0}) (pX : X ⟶ baseC) (pY : Y ⟶ baseC) (f : X ⟶ Y),
      f ≫ pY = pX →
      IsSmoothComplexVariety pX →
      IsSmoothComplexVariety pY →
      IsZariskiLocallyTrivialCStarBundle pY f →
      ∃ (E : Y.Modules) (P : Scheme.{0}) (π : P ⟶ Y) (s₁ s₂ : Y ⟶ P)
        (W : P.Opens) (e : X ≅ W.toScheme),
        IsLocallyFreeOfRank 2 E ∧
        IsProjectivization E π ∧
        s₁ ≫ π = 𝟙 Y ∧
        s₂ ≫ π = 𝟙 Y ∧
        s₁ ≠ s₂ ∧
        (W : Set P) = (Set.range s₁ ∪ Set.range s₂)ᶜ ∧
        e.hom ≫ W.ι ≫ π = f := by
  sorry

end OMA.S_mo_254248
