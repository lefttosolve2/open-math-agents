import Mathlib

/-!
# The Gysin map for a singular hypersurface

Source: https://mathoverflow.net/questions/104336

Let `X` be a projective complex manifold and `Y ⊂ X` an irreducible hypersurface. Given a
desingularization `f : Ỹ → Y` and the inclusion `i : Y ↪ X`, one considers the composite map
`H^i(Y, ℚ) → H^i(Ỹ, ℚ) → H^{i+2}(X, ℚ)` where the first map is `f^*` and the second is the
Poincaré dual to `(i ∘ f)^*` (the Gysin map). The question asks whether the resulting sequence
`H^i(Y, ℚ) → H^{i+2}(X, ℚ) → H^{i+2}(X \ Y, ℚ)` is exact, as in the smooth case.

Formalization notes:
* Complex projective space `ℂℙ^N` is `ComplexProj N`, the quotient of `ℂ^{N+1} \ {0}` by `ℂˣ`
  with its quotient topology and standard affine charts `affineEmbed N j`.
* Projective complex manifolds, irreducible hypersurfaces, and desingularizations are defined
  using homogeneous polynomial zero loci and local biholomorphic submanifold/morphism charts.
* Rational singular cohomology `SingularCohomology Z k` is the `k`-th cohomology `ℚ`-vector space
  of the dual of Mathlib's singular chain complex `singularChainComplexFunctor (ModuleCat ℚ)`.
* `main` states the affirmative answer in the form: for every projective complex manifold `X` of
  dimension `d ≥ 1`, every irreducible hypersurface `Y ⊂ X`, every desingularization `f : Ỹ → Y`,
  and every degree `i : ℕ`, there exists a `ℚ`-linear Gysin map `H^i(Ỹ, ℚ) → H^{i+2}(X, ℚ)`
  making `H^i(Y, ℚ) → H^{i+2}(X, ℚ) → H^{i+2}(X \ Y, ℚ)` exact. In particular, any refutation of
  `main` disproves exactness for the Poincaré-dual Gysin map (and indeed for every linear map).
-/

namespace OMA.S_mo_104336

open CategoryTheory AlgebraicTopology

/-- Complex projective `N`-space `ℂℙ^N` equipped with the quotient topology from
`ℂ^{N+1} \ {0}`. -/
abbrev ComplexProj (N : ℕ) : Type :=
  Quotient (projectivizationSetoid ℂ (Fin (N + 1) → ℂ))

/-- The `j`-th standard affine embedding `ℂ^N → ℂℙ^N`, inserting `1` at coordinate `j`. -/
noncomputable def affineEmbed (N : ℕ) (j : Fin (N + 1)) (w : Fin N → ℂ) : ComplexProj N :=
  Quotient.mk (projectivizationSetoid ℂ (Fin (N + 1) → ℂ))
    ⟨j.insertNth (1 : ℂ) w,
      fun h => one_ne_zero
        ((Fin.insertNth_apply_same (α := fun _ => ℂ) j (1 : ℂ) w).symm.trans (congrFun h j))⟩

/-- The zero locus in `ℂℙ^N` of a finite collection of polynomials in `N + 1` variables. -/
def projZeroLocus {N : ℕ} (P : Finset (MvPolynomial (Fin (N + 1)) ℂ)) : Set (ComplexProj N) :=
  {p | ∀ F ∈ P, ∀ v : {v : Fin (N + 1) → ℂ // v ≠ 0},
    Quotient.mk (projectivizationSetoid ℂ (Fin (N + 1) → ℂ)) v = p →
      MvPolynomial.eval v.1 F = 0}

/-- A subset of `ℂℙ^N` is projective algebraic if it is the zero locus of a finite family of
homogeneous complex polynomials. -/
def IsProjectiveAlgebraic (N : ℕ) (S : Set (ComplexProj N)) : Prop :=
  ∃ P : Finset (MvPolynomial (Fin (N + 1)) ℂ),
    (∀ F ∈ P, ∃ deg : ℕ, F.IsHomogeneous deg) ∧ S = projZeroLocus P

/-- `S ⊆ ℂℙ^N` is locally a `d`-dimensional complex submanifold at `p`: in some standard affine
chart around `p`, `S` is flattened to `ℂ^d × {0}` by a local biholomorphism. -/
def IsComplexSubmanifoldAt (N d : ℕ) (S : Set (ComplexProj N)) (p : ComplexProj N) : Prop :=
  p ∈ S ∧
    ∃ (j : Fin (N + 1)) (w₀ : Fin N → ℂ) (U V : Set (Fin N → ℂ))
      (φ ψ : (Fin N → ℂ) → (Fin N → ℂ)),
      affineEmbed N j w₀ = p ∧ IsOpen U ∧ IsOpen V ∧ w₀ ∈ U ∧
      DifferentiableOn ℂ φ U ∧ DifferentiableOn ℂ ψ V ∧
      (∀ w ∈ U, φ w ∈ V ∧ ψ (φ w) = w) ∧
      (∀ u ∈ V, ψ u ∈ U ∧ φ (ψ u) = u) ∧
      (∀ w ∈ U, affineEmbed N j w ∈ S ↔ ∀ k : Fin N, d ≤ k.1 → φ w k = 0)

/-- The `d`-dimensional smooth locus of `S ⊆ ℂℙ^N`. -/
def smoothLocus (N d : ℕ) (S : Set (ComplexProj N)) : Set (ComplexProj N) :=
  {p ∈ S | IsComplexSubmanifoldAt N d S p}

/-- A connected smooth projective complex manifold of complex dimension `d` in `ℂℙ^N`. -/
def IsProjectiveComplexManifold (N d : ℕ) (X : Set (ComplexProj N)) : Prop :=
  IsClosed X ∧ X.Nonempty ∧ IsConnected X ∧ IsProjectiveAlgebraic N X ∧
    ∀ p ∈ X, IsComplexSubmanifoldAt N d X p

/-- An irreducible hypersurface `Y ⊂ X` inside a `d`-dimensional projective complex manifold `X`:
a nonempty proper closed Zariski-irreducible projective subvariety whose `(d - 1)`-dimensional
smooth locus is nonempty and dense in `Y`. -/
def IsIrreducibleHypersurface (N d : ℕ) (X Y : Set (ComplexProj N)) : Prop :=
  1 ≤ d ∧ Y ⊆ X ∧ Y ≠ X ∧ IsClosed Y ∧ Y.Nonempty ∧ IsProjectiveAlgebraic N Y ∧
    (∀ Y₁ Y₂ : Set (ComplexProj N),
      IsProjectiveAlgebraic N Y₁ → IsProjectiveAlgebraic N Y₂ →
      Y ⊆ Y₁ ∪ Y₂ → Y ⊆ Y₁ ∨ Y ⊆ Y₂) ∧
    (smoothLocus N (d - 1) Y).Nonempty ∧ Y ⊆ closure (smoothLocus N (d - 1) Y)

/-- A map `f : A → B` between subsets of complex projective spaces is holomorphic if around every
point it extends locally in standard affine charts to a holomorphic map `ℂ^M → ℂ^N`. -/
def IsHolomorphicProjMap (M N : ℕ) (A : Set (ComplexProj M)) (B : Set (ComplexProj N))
    (f : A → B) : Prop :=
  ∀ y : A,
    ∃ (jM : Fin (M + 1)) (jN : Fin (N + 1)) (w₀ : Fin M → ℂ)
      (U : Set (Fin M → ℂ)) (g : (Fin M → ℂ) → (Fin N → ℂ)),
      affineEmbed M jM w₀ = y.1 ∧ IsOpen U ∧ w₀ ∈ U ∧ DifferentiableOn ℂ g U ∧
      ∀ w ∈ U, ∀ hw : affineEmbed M jM w ∈ A,
        affineEmbed N jN (g w) = (f ⟨affineEmbed M jM w, hw⟩).1

/-- A desingularization `f : Ỹ → Y` of an irreducible hypersurface `Y` in a `d`-dimensional
projective complex manifold: a surjective holomorphic map from a `(d - 1)`-dimensional projective
complex manifold `Ỹ` restricting to a biholomorphism over a dense open subset of `Y_reg`. -/
def IsDesingularization (N d M : ℕ) (Y : Set (ComplexProj N)) (Ytilde : Set (ComplexProj M))
    (f : Ytilde → Y) : Prop :=
  IsProjectiveComplexManifold M (d - 1) Ytilde ∧
    Continuous f ∧ Function.Surjective f ∧ IsHolomorphicProjMap M N Ytilde Y f ∧
    ∃ (U : Set (ComplexProj N)) (g : ↥(Y ∩ U) → Ytilde),
      IsOpen U ∧ Y ∩ U ⊆ smoothLocus N (d - 1) Y ∧ Y ⊆ closure (Y ∩ U) ∧
      Ytilde ⊆ closure {y : ComplexProj M | ∃ hy : y ∈ Ytilde, (f ⟨y, hy⟩).1 ∈ U} ∧
      Continuous g ∧ IsHolomorphicProjMap N M (Y ∩ U) Ytilde g ∧
      (∀ y : ↥(Y ∩ U), (f (g y)).1 = y.1) ∧
      (∀ x : Ytilde, ∀ hx : (f x).1 ∈ U, g ⟨(f x).1, (f x).2, hx⟩ = x)

/-- Rational singular chain complex of a topological space, via Mathlib's
`singularChainComplexFunctor`. -/
noncomputable def singChainQ (Z : Type) [TopologicalSpace Z] :
    ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of Z)

/-- The `k`-th singular coboundary map `C^k(Z; ℚ) → C^{k+1}(Z; ℚ)`, dual to `∂_{k+1}`. -/
noncomputable def cochainDiff (Z : Type) [TopologicalSpace Z] (k : ℕ) :
    Module.Dual ℚ ((singChainQ Z).X k) →ₗ[ℚ] Module.Dual ℚ ((singChainQ Z).X (k + 1)) :=
  Module.Dual.transpose (R := ℚ) (((singChainQ Z).d (k + 1) k).hom)

/-- The submodule of singular `k`-cocycles `Z^k(Z; ℚ) = ker δ^k`. -/
noncomputable def singCocycles (Z : Type) [TopologicalSpace Z] (k : ℕ) :
    Submodule ℚ (Module.Dual ℚ ((singChainQ Z).X k)) :=
  LinearMap.ker (cochainDiff Z k)

/-- The submodule of singular `k`-coboundaries `B^k(Z; ℚ)`. -/
noncomputable def singCoboundaries (Z : Type) [TopologicalSpace Z] :
    (k : ℕ) → Submodule ℚ (Module.Dual ℚ ((singChainQ Z).X k))
  | 0 => ⊥
  | k + 1 => LinearMap.range (cochainDiff Z k)

/-- The `k`-th rational singular cohomology `H^k(Z; ℚ) = Z^k(Z; ℚ) / B^k(Z; ℚ)`. -/
noncomputable def SingularCohomology (Z : Type) [TopologicalSpace Z] (k : ℕ) : Type :=
  singCocycles Z k ⧸ (singCoboundaries Z k).comap (singCocycles Z k).subtype

noncomputable instance instAddCommGroupSingularCohomology (Z : Type) [TopologicalSpace Z] (k : ℕ) :
    AddCommGroup (SingularCohomology Z k) :=
  Submodule.Quotient.addCommGroup _

noncomputable instance instModuleSingularCohomology (Z : Type) [TopologicalSpace Z] (k : ℕ) :
    Module ℚ (SingularCohomology Z k) :=
  Submodule.Quotient.module _

/-- Chain map induced by a continuous map `f : Z₁ → Z₂`. -/
noncomputable def singChainMapQ {Z₁ Z₂ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    (f : Z₁ → Z₂) (hf : Continuous f) : singChainQ Z₁ ⟶ singChainQ Z₂ :=
  ((singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).map
    (TopCat.ofHom ⟨f, hf⟩)

/-- Cochain pullback `f^* : C^k(Z₂; ℚ) → C^k(Z₁; ℚ)` induced by a continuous map `f`. -/
noncomputable def cochainPullback {Z₁ Z₂ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    (f : Z₁ → Z₂) (hf : Continuous f) (k : ℕ) :
    Module.Dual ℚ ((singChainQ Z₂).X k) →ₗ[ℚ] Module.Dual ℚ ((singChainQ Z₁).X k) :=
  Module.Dual.transpose (R := ℚ) (((singChainMapQ f hf).f k).hom)

/-- Pullback on singular cocycles. -/
noncomputable def cocyclePullback {Z₁ Z₂ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    (f : Z₁ → Z₂) (hf : Continuous f) (k : ℕ) :
    singCocycles Z₂ k →ₗ[ℚ] singCocycles Z₁ k :=
  LinearMap.codRestrict (singCocycles Z₁ k)
    ((cochainPullback f hf k).comp (singCocycles Z₂ k).subtype)
    (fun α => LinearMap.ext fun c =>
      (congrArg α.1
        (congrFun (congrArg DFunLike.coe
          (congrArg ModuleCat.Hom.hom ((singChainMapQ f hf).comm (k + 1) k).symm)) c)).trans
        (congrFun (congrArg DFunLike.coe α.2) (((singChainMapQ f hf).f (k + 1)).hom c)))

/-- Pullback `f^* : H^k(Z₂; ℚ) → H^k(Z₁; ℚ)` induced on rational singular cohomology by a
continuous map `f : Z₁ → Z₂`. -/
noncomputable def cohomPullback {Z₁ Z₂ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    (f : Z₁ → Z₂) (hf : Continuous f) :
    (k : ℕ) → SingularCohomology Z₂ k →ₗ[ℚ] SingularCohomology Z₁ k
  | 0 =>
    Submodule.mapQ _ _ (cocyclePullback f hf 0)
      (fun _ h => Submodule.mem_comap.mpr
        (Eq.trans (congrArg (cochainPullback f hf 0) h) (map_zero _)))
  | k + 1 =>
    Submodule.mapQ _ _ (cocyclePullback f hf (k + 1))
      (fun _ h =>
        Exists.elim h fun β hβ =>
          ⟨cochainPullback f hf k β,
            LinearMap.ext fun c =>
              (congrArg β
                (congrFun (congrArg DFunLike.coe
                  (congrArg ModuleCat.Hom.hom
                    ((singChainMapQ f hf).comm (k + 1) k).symm)) c)).trans
                (congrFun (congrArg DFunLike.coe hβ)
                  (((singChainMapQ f hf).f (k + 1)).hom c))⟩)

/-- The inclusion of the open complement `X \ Y ↪ X`. -/
def openComplIncl {N : ℕ} (X Y : Set (ComplexProj N)) : ↥(X \ Y) → ↥X :=
  fun x => ⟨x.1, x.2.1⟩

/-- Affirmative answer to MathOverflow 104336: for every projective complex manifold `X` of
dimension `d ≥ 1`, every irreducible hypersurface `Y ⊂ X`, every desingularization `f : Ỹ → Y`,
and every degree `i`, there is a `ℚ`-linear Gysin map `H^i(Ỹ, ℚ) → H^{i+2}(X, ℚ)` making the
sequence `H^i(Y, ℚ) → H^{i+2}(X, ℚ) → H^{i+2}(X \ Y, ℚ)` exact. -/
theorem main :
    ∀ (N d : ℕ) (X Y : Set (ComplexProj N)),
      IsProjectiveComplexManifold N d X →
      IsIrreducibleHypersurface N d X Y →
      ∀ (M : ℕ) (Ytilde : Set (ComplexProj M)) (f : Ytilde → Y)
        (hf : IsDesingularization N d M Y Ytilde f) (i : ℕ),
        ∃ gysin : SingularCohomology (↥Ytilde) i →ₗ[ℚ] SingularCohomology (↥X) (i + 2),
          LinearMap.range (gysin.comp (cohomPullback f hf.2.1 i)) =
            LinearMap.ker (cohomPullback (openComplIncl X Y)
              (Continuous.subtype_mk continuous_subtype_val (fun x => x.2.1)) (i + 2)) := by
  sorry

end OMA.S_mo_104336
