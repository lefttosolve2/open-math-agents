import Mathlib

/-!
# Extending a Hermitian vector bundle to a Riemannian double

Source: https://mathoverflow.net/questions/396842

Given a compact smooth Riemannian manifold with boundary `M`, a smooth Hermitian
complex vector bundle `E → M` equipped with a compatible connection, and a smooth
Riemannian double `Mtilde` of `M`, does `(E, h, ∇)` always extend smoothly to a
Hermitian complex vector bundle with a compatible connection over `Mtilde`?
-/

namespace OMA.S_mo_396842

open scoped Manifold ContDiff
open Bundle

/-- Model with corners for smooth `n`-manifolds with boundary. -/
noncomputable abbrev boundaryModel (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

/-- Model with corners for smooth boundaryless `n`-manifolds. -/
noncomputable abbrev interiorModel (n : ℕ) :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))

/-- Smooth tangent vector fields on a manifold `M` modeled on `I`. -/
abbrev SmoothVectorField {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :=
  ContMDiffSection I E ∞ (TangentSpace I : M → Type)

/-- A smooth Riemannian metric on a smooth manifold `M` modeled on `I`. -/
structure RiemannianMetric {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] where
  inner : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ
  symm : ∀ (x : M) (u v : TangentSpace I x), inner x u v = inner x v u
  pos : ∀ (x : M) (u : TangentSpace I x), u ≠ 0 → 0 < inner x u u
  smooth : ∀ X Y : SmoothVectorField I M,
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => inner x (X x) (Y x))

/-- `Mtilde` (with Riemannian metric `gtilde`) is a smooth Riemannian double of the
compact Riemannian manifold with boundary `(M, gM)`: it is obtained by gluing two
smoothly embedded copies of `M` along `∂M` via the identity, with the first copy
embedded isometrically. -/
structure IsRiemannianDouble (n : ℕ) [NeZero n]
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (boundaryModel n) ∞ M]
    (gM : RiemannianMetric (boundaryModel n) M)
    (Mtilde : Type) [TopologicalSpace Mtilde]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Mtilde]
    [IsManifold (interiorModel n) ∞ Mtilde]
    (gtilde : RiemannianMetric (interiorModel n) Mtilde) where
  embed₁ : M → Mtilde
  embed₂ : M → Mtilde
  smooth₁ : ContMDiff (boundaryModel n) (interiorModel n) ∞ embed₁
  smooth₂ : ContMDiff (boundaryModel n) (interiorModel n) ∞ embed₂
  injective₁ : Function.Injective embed₁
  injective₂ : Function.Injective embed₂
  immersion₁ : ∀ x : M,
    Function.Injective (mfderiv (boundaryModel n) (interiorModel n) embed₁ x)
  immersion₂ : ∀ x : M,
    Function.Injective (mfderiv (boundaryModel n) (interiorModel n) embed₂ x)
  cover : Set.range embed₁ ∪ Set.range embed₂ = Set.univ
  agree_boundary : ∀ x : M, (boundaryModel n).IsBoundaryPoint x →
    embed₁ x = embed₂ x
  overlap : ∀ x y : M, embed₁ x = embed₂ y →
    x = y ∧ (boundaryModel n).IsBoundaryPoint x
  isometric₁ : ∀ (x : M) (u v : TangentSpace (boundaryModel n) x),
    gtilde.inner (embed₁ x)
      (mfderiv (boundaryModel n) (interiorModel n) embed₁ x u)
      (mfderiv (boundaryModel n) (interiorModel n) embed₁ x v) =
    gM.inner x u v

/-- A smooth Hermitian metric on a smooth complex vector bundle `E → M`
(conjugate-linear in the first argument and `ℂ`-linear in the second). -/
structure HermitianMetric {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace HB] (I : ModelWithCorners ℝ EB HB)
    {M : Type} [TopologicalSpace M] [ChartedSpace HB M]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] where
  inner : ∀ x : M, E x → E x → ℂ
  add_right : ∀ (x : M) (u v w : E x),
    inner x u (v + w) = inner x u v + inner x u w
  smul_right : ∀ (x : M) (c : ℂ) (u v : E x),
    inner x u (c • v) = c * inner x u v
  conj_symm : ∀ (x : M) (u v : E x),
    starRingEnd ℂ (inner x u v) = inner x v u
  pos_re : ∀ (x : M) (u : E x), u ≠ 0 → 0 < (inner x u u).re
  smooth : ∀ s t : ContMDiffSection I F ∞ E,
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => inner x (s x) (t x))

/-- A smooth linear connection on a smooth complex vector bundle `E → M` compatible
with a Hermitian metric `h`. -/
structure CompatibleConnection {EB HB : Type} [NormedAddCommGroup EB]
    [NormedSpace ℝ EB] [TopologicalSpace HB] (I : ModelWithCorners ℝ EB HB)
    {M : Type} [TopologicalSpace M] [ChartedSpace HB M] [IsManifold I ∞ M]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E] [VectorBundle ℂ F E]
    [ContMDiffVectorBundle ∞ F E I]
    (h : HermitianMetric I F E) where
  covDeriv : SmoothVectorField I M →
    ContMDiffSection I F ∞ E → ContMDiffSection I F ∞ E
  add_vec : ∀ (X Y : SmoothVectorField I M) (s : ContMDiffSection I F ∞ E) (x : M),
    covDeriv (X + Y) s x = covDeriv X s x + covDeriv Y s x
  smul_vec : ∀ (f : M → ℝ) (X fX : SmoothVectorField I M)
      (s : ContMDiffSection I F ∞ E) (x : M),
    ContMDiff I 𝓘(ℝ, ℝ) ∞ f → (∀ y, fX y = f y • X y) →
    covDeriv fX s x = f x • covDeriv X s x
  add_sec : ∀ (X : SmoothVectorField I M) (s t : ContMDiffSection I F ∞ E) (x : M),
    covDeriv X (s + t) x = covDeriv X s x + covDeriv X t x
  smul_const : ∀ (X : SmoothVectorField I M) (c : ℂ)
      (s cs : ContMDiffSection I F ∞ E) (x : M),
    (∀ y, cs y = c • s y) → covDeriv X cs x = c • covDeriv X s x
  leibniz : ∀ (X : SmoothVectorField I M) (f : M → ℂ)
      (s fs : ContMDiffSection I F ∞ E) (x : M),
    ContMDiff I 𝓘(ℝ, ℂ) ∞ f → (∀ y, fs y = f y • s y) →
    covDeriv X fs x =
      (show ℂ from mfderiv I 𝓘(ℝ, ℂ) f x (X x)) • s x + f x • covDeriv X s x
  metric_compat : ∀ (X : SmoothVectorField I M)
      (s t : ContMDiffSection I F ∞ E) (x : M),
    mfderiv I 𝓘(ℝ, ℂ) (fun y => h.inner y (s y) (t y)) x (X x) =
      h.inner x (covDeriv X s x) (t x) + h.inner x (s x) (covDeriv X t x)

/-- A smooth extension of a Hermitian vector bundle `(E, h, ∇)` from `M` to its
Riemannian double `Mtilde` along `dbl.embed₁`: a smooth complex vector bundle
`Etilde → Mtilde` with smooth Hermitian metric `htilde`, compatible connection
`nablatilde`, and a smooth fiberwise unitary bundle isomorphism `E ≃ embed₁* Etilde`
intertwining `∇` and `nablatilde`. -/
def ExtendsToDouble (n : ℕ) [NeZero n]
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (boundaryModel n) ∞ M]
    (gM : RiemannianMetric (boundaryModel n) M)
    (Mtilde : Type) [TopologicalSpace Mtilde]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Mtilde]
    [IsManifold (interiorModel n) ∞ Mtilde]
    (gtilde : RiemannianMetric (interiorModel n) Mtilde)
    (dbl : IsRiemannianDouble n M gM Mtilde gtilde)
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E] [VectorBundle ℂ F E]
    [ContMDiffVectorBundle ∞ F E (boundaryModel n)]
    (h : HermitianMetric (boundaryModel n) F E)
    (nabla : CompatibleConnection (boundaryModel n) F E h) : Prop :=
  ∃ (Etilde : Mtilde → Type)
    (_ : ∀ q, AddCommGroup (Etilde q))
    (_ : ∀ q, Module ℂ (Etilde q))
    (_ : TopologicalSpace (TotalSpace F Etilde))
    (_ : ∀ q, TopologicalSpace (Etilde q))
    (_ : FiberBundle F Etilde)
    (_ : VectorBundle ℝ F Etilde)
    (_ : VectorBundle ℂ F Etilde)
    (_ : ContMDiffVectorBundle ∞ F Etilde (interiorModel n))
    (htilde : HermitianMetric (interiorModel n) F Etilde)
    (nablatilde : CompatibleConnection (interiorModel n) F Etilde htilde)
    (iso : ∀ x : M, E x ≃ₗ[ℂ] Etilde (dbl.embed₁ x)),
    ContMDiff ((boundaryModel n).prod 𝓘(ℝ, F)) ((interiorModel n).prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace F E =>
        TotalSpace.mk' F (dbl.embed₁ p.proj) (iso p.proj p.snd)) ∧
    (∀ stilde : ContMDiffSection (interiorModel n) F ∞ Etilde,
      ContMDiff (boundaryModel n) ((boundaryModel n).prod 𝓘(ℝ, F)) ∞
        (fun x => TotalSpace.mk' F x ((iso x).symm (stilde (dbl.embed₁ x))))) ∧
    (∀ s : ContMDiffSection (boundaryModel n) F ∞ E,
      ∃ stilde : ContMDiffSection (interiorModel n) F ∞ Etilde,
        ∀ x : M, stilde (dbl.embed₁ x) = iso x (s x)) ∧
    (∀ (x : M) (u v : E x),
      htilde.inner (dbl.embed₁ x) (iso x u) (iso x v) = h.inner x u v) ∧
    (∀ (X : SmoothVectorField (boundaryModel n) M)
        (Xtilde : SmoothVectorField (interiorModel n) Mtilde)
        (s : ContMDiffSection (boundaryModel n) F ∞ E)
        (stilde : ContMDiffSection (interiorModel n) F ∞ Etilde) (x : M),
      Xtilde (dbl.embed₁ x) =
        mfderiv (boundaryModel n) (interiorModel n) dbl.embed₁ x (X x) →
      (∀ y : M, stilde (dbl.embed₁ y) = iso y (s y)) →
      nablatilde.covDeriv Xtilde stilde (dbl.embed₁ x) =
        iso x (nabla.covDeriv X s x))

/-- Every smooth Hermitian vector bundle with a compatible connection on a compact
smooth Riemannian manifold with boundary extends smoothly to a Hermitian vector
bundle with a compatible connection on any smooth Riemannian double. -/
theorem main :
    ∀ (n : ℕ) [NeZero n]
      (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
      [IsManifold (boundaryModel n) ∞ M]
      (gM : RiemannianMetric (boundaryModel n) M)
      (Mtilde : Type) [TopologicalSpace Mtilde] [T2Space Mtilde]
      [SecondCountableTopology Mtilde] [CompactSpace Mtilde]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) Mtilde]
      [IsManifold (interiorModel n) ∞ Mtilde]
      (gtilde : RiemannianMetric (interiorModel n) Mtilde)
      (dbl : IsRiemannianDouble n M gM Mtilde gtilde)
      (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
      [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
      [FiberBundle F E] [VectorBundle ℝ F E] [VectorBundle ℂ F E]
      [ContMDiffVectorBundle ∞ F E (boundaryModel n)]
      (h : HermitianMetric (boundaryModel n) F E)
      (nabla : CompatibleConnection (boundaryModel n) F E h),
      ExtendsToDouble n M gM Mtilde gtilde dbl F E h nabla := by
  sorry

end OMA.S_mo_396842
