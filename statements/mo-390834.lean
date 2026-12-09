import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.Topology.Algebra.Module.ModuleTopology

open NumberField IsDedekindDomain
open scoped TensorProduct

/-!
# Question on Iwasawa decomposition of unitary groups over adele ring

Source: https://mathoverflow.net/questions/390834

Let `E / F` be a quadratic extension of number fields, `(V, B)` a finite-dimensional
nondegenerate Hermitian vector space over `E`, and `A` the adele ring of `F`. Assume
`e ∈ V` satisfies `B e e = 1` and let `V'` be the orthogonal complement of `E · e` in `V`.
Let `P₀'` be a minimal parabolic subgroup of `U(V')`, and let `P₀` be a minimal parabolic
subgroup of `U(V)` contained in the parabolic subgroup of `U(V)` stabilizing the isotropic
flag of `V'` defining `P₀'`. A maximal compact subgroup `K = ∏_v K_v` of `U(V)(A)` is
called good (following Moeglin-Waldspurger, *Spectral Decomposition and Eisenstein Series*,
Section I.1.4) if `U(V)(A) = P₀(A) K` and, for every standard parabolic subgroup `P = M U`
of `U(V)`, `P(A) ∩ K = (M(A) ∩ K)(U(A) ∩ K)` and `M(A) ∩ K` is a maximal compact subgroup
of `M(A)`.

This formalizes the second question of the post: if we choose a good maximal compact
subgroup `K'` of `U(V')(A)`, can we always choose a good maximal compact subgroup `K` of
`U(V)(A)` such that `K' ⊂ K`?
-/

namespace OMA.S_mo_390834

section UnitarySetup

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {σ : E ≃ₐ[F] E}
variable {V : Type*} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]

/-- Predicate that a `σ`-sesquilinear form `B` on `V` is nondegenerate Hermitian. -/
def IsHermitianSpace (B : V →ₗ[E] V →ₛₗ[σ.toRingHom] E) : Prop :=
  (∀ u v : V, B v u = σ (B u v)) ∧ B.Nondegenerate

/-- The underlying `F`-bilinear form `V →ₗ[F] V →ₗ[F] E` of a `σ`-sesquilinear form `B`. -/
def toFBilin (B : V →ₗ[E] V →ₛₗ[σ.toRingHom] E) : LinearMap.BilinMap F V E where
  toFun u :=
    { toFun := fun v => B u v
      map_add' := fun v w => map_add (B u) v w
      map_smul' := fun c v =>
        (congrArg (B u) (algebraMap_smul E c v).symm).trans
          (((B u).map_smulₛₗ (algebraMap F E c) v).trans
            ((congrArg (· * B u v) (σ.commutes c)).trans (Algebra.smul_def c (B u v)).symm)) }
  map_add' u v := LinearMap.ext fun w => LinearMap.add_apply (B u) (B v) w ▸
    congrArg (· w) (map_add B u v)
  map_smul' c u := LinearMap.ext fun w =>
    (congrArg (fun x => B x w) (algebraMap_smul E c u).symm).trans
      ((congrArg (· w) (map_smul B (algebraMap F E c) u)).trans
        (Algebra.smul_def c (B u w)).symm)

/-- The orthogonal complement `{v ∈ V | ∀ u ∈ U, B v u = 0}` of an `E`-subspace `U`. -/
def orthSubmodule (B : V →ₗ[E] V →ₛₗ[σ.toRingHom] E) (U : Submodule E V) : Submodule E V :=
  ⨅ u ∈ U, LinearMap.ker (B.flip u)

/-- Scalar action of `a : E` on `R ⊗[F] V` as an `R`-linear endomorphism. -/
noncomputable def scalarAction (R : Type*) [CommRing R] [Algebra F R] (a : E) :
    Module.End R (R ⊗[F] V) :=
  (DistribSMul.toLinearMap F V a).baseChange R

/-- The group `U(V)(R)` of `R`-points of the unitary group of `(V, B)`. -/
noncomputable def UnitaryPoints (B : V →ₗ[E] V →ₛₗ[σ.toRingHom] E)
    (R : Type*) [CommRing R] [Algebra F R] :
    Subgroup (LinearMap.GeneralLinearGroup R (R ⊗[F] V)) where
  carrier := {g |
    (∀ a : E, g.val.comp (scalarAction (F := F) (V := V) R a) =
      (scalarAction (F := F) (V := V) R a).comp g.val) ∧
    (∀ x y : R ⊗[F] V,
      (toFBilin B).baseChange R (g.val x) (g.val y) = (toFBilin B).baseChange R x y)}
  one_mem' := ⟨fun _ => rfl, fun _ _ => rfl⟩
  mul_mem' {g₁ g₂} h₁ h₂ :=
    ⟨fun a => LinearMap.ext fun x =>
      (congrArg g₁.val (LinearMap.congr_fun (h₂.1 a) x)).trans
        (LinearMap.congr_fun (h₁.1 a) (g₂.val x)),
     fun x y => (h₁.2 (g₂.val x) (g₂.val y)).trans (h₂.2 x y)⟩
  inv_mem' {g} h :=
    have hinv : ∀ z, g.inv (g.val z) = z := LinearMap.congr_fun g.inv_val
    have hval : ∀ z, g.val (g.inv z) = z := LinearMap.congr_fun g.val_inv
    ⟨fun a => LinearMap.ext fun x =>
      (congrArg (fun z => g.inv (scalarAction R a z)) (hval x).symm).trans
        ((congrArg g.inv (LinearMap.congr_fun (h.1 a) (g.inv x)).symm).trans
          (hinv (scalarAction R a (g.inv x)))),
     fun x y => (h.2 (g.inv x) (g.inv y)).symm.trans
      (congrArg₂ (fun u v => (toFBilin B).baseChange R u v) (hval x) (hval y))⟩

/-- Canonical topology on `U(V)(R)` induced from `g ↦ (g, g⁻¹)` and the `R`-module topology. -/
noncomputable abbrev unitaryTopology (B : V →ₗ[E] V →ₛₗ[σ.toRingHom] E)
    (R : Type*) [CommRing R] [Algebra F R] [TopologicalSpace R] :
    TopologicalSpace (UnitaryPoints B R) :=
  @TopologicalSpace.induced (UnitaryPoints B R)
    ((V → R ⊗[F] V) × (V → R ⊗[F] V))
    (fun g => (fun v => g.1.val (1 ⊗ₜ[F] v), fun v => g.1.inv (1 ⊗ₜ[F] v)))
    (@instTopologicalSpaceProd _ _
      (@Pi.topologicalSpace _ _ (fun _ => moduleTopology R (R ⊗[F] V)))
      (@Pi.topologicalSpace _ _ (fun _ => moduleTopology R (R ⊗[F] V))))

/-- Predicate that `g ∈ U(V)(R)` is the canonical image of `g' ∈ U(V')(R)` acting as `1` on
`e` and as `g'` on `V' = (E · e)⊥`. -/
def IsOrthImage (B : V →ₗ[E] V →ₛₗ[σ.toRingHom] E) (e : V)
    (R : Type*) [CommRing R] [Algebra F R]
    (g' : UnitaryPoints (B.domRestrict₁₂
      (orthSubmodule B (Submodule.span E {e})) (orthSubmodule B (Submodule.span E {e}))) R)
    (g : UnitaryPoints B R) : Prop :=
  g.1.val (1 ⊗ₜ[F] e) = 1 ⊗ₜ[F] e ∧
    ∀ w : orthSubmodule B (Submodule.span E {e}),
      g.1.val (1 ⊗ₜ[F] w.1) =
        (((orthSubmodule B (Submodule.span E {e})).restrictScalars F).subtype.baseChange R)
          (g'.1.val (1 ⊗ₜ[F] w))

/-- Compatibility of `g ∈ U(V)(R)` and `g_S ∈ U(V)(S)` under base change along `φ : R →ₐ[F] S`. -/
def ProjectsAlong (B : V →ₗ[E] V →ₛₗ[σ.toRingHom] E)
    {R S : Type*} [CommRing R] [Algebra F R] [CommRing S] [Algebra F S]
    (φ : R →ₐ[F] S) (g : UnitaryPoints B R) (gS : UnitaryPoints B S) : Prop :=
  ∀ v : V,
    TensorProduct.map φ.toLinearMap (LinearMap.id : V →ₗ[F] V) (g.1.val (1 ⊗ₜ[F] v)) =
      gS.1.val (1 ⊗ₜ[F] v)

/-- Base change of an `E`-subspace `U ≤ V` to an `R`-submodule of `R ⊗[F] V`. -/
noncomputable def baseSubspace (R : Type*) [CommRing R] [Algebra F R]
    (U : Submodule E V) : Submodule R (R ⊗[F] V) :=
  (U.restrictScalars F).baseChange R

/-- Predicate that `g ∈ U(V)(R)` stabilizes `R ⊗[F] U`. -/
def StabilizesSubspace (B : V →ₗ[E] V →ₛₗ[σ.toRingHom] E)
    (R : Type*) [CommRing R] [Algebra F R]
    (U : Submodule E V) (g : UnitaryPoints B R) : Prop :=
  baseSubspace (F := F) R U ≤ (baseSubspace (F := F) R U).comap g.1.val ∧
    baseSubspace (F := F) R U ≤ (baseSubspace (F := F) R U).comap g.1.inv

/-- Predicate that `g ∈ U(V)(R)` acts trivially on `(R ⊗[F] U) / (R ⊗[F] W)`. -/
def ActsTriviallyMod (B : V →ₗ[E] V →ₛₗ[σ.toRingHom] E)
    (R : Type*) [CommRing R] [Algebra F R]
    (U W : Submodule E V) (g : UnitaryPoints B R) : Prop :=
  baseSubspace (F := F) R U ≤
    (baseSubspace (F := F) R W).comap (g.1.val - LinearMap.id)

/-- A maximal isotropic flag `0 < W₀ < W₁ < ⋯ < W_{r-1}` in `(V, B)`, defining a minimal
`F`-parabolic subgroup of `U(V)`. -/
structure MaxIsotropicFlag (B : V →ₗ[E] V →ₛₗ[σ.toRingHom] E) where
  rank : ℕ
  space : Fin rank → Submodule E V
  mono : Monotone space
  finrank_eq : ∀ i : Fin rank, Module.finrank E (space i) = (i : ℕ) + 1
  isotropic : ∀ (i : Fin rank), ∀ u ∈ space i, ∀ v ∈ space i, B u v = 0
  maximal : ∀ v : V, B v v = 0 →
    (∀ (i : Fin rank), ∀ w ∈ space i, B v w = 0) → v = 0 ∨ ∃ i : Fin rank, v ∈ space i

/-- A hyperbolic splitting of a maximal isotropic flag `flag`, specifying a Levi subgroup
`M₀` of the minimal parabolic `P₀` and hence the Levi decomposition `P = M U` of every
standard parabolic subgroup `P ⊇ P₀`. -/
structure HyperbolicSplitting {B : V →ₗ[E] V →ₛₗ[σ.toRingHom] E}
    (flag : MaxIsotropicFlag B) where
  x : Fin flag.rank → V
  y : Fin flag.rank → V
  hx_iso : ∀ i j : Fin flag.rank, B (x i) (x j) = 0
  hy_iso : ∀ i j : Fin flag.rank, B (y i) (y j) = 0
  hxy : ∀ i j : Fin flag.rank, B (x i) (y j) = if i = j then 1 else 0
  span_eq : ∀ i : Fin flag.rank,
    flag.space i = Submodule.span E (x '' {j : Fin flag.rank | j ≤ i})

/-- The standard parabolic subgroup `P_J(R)` of `U(V)(R)` associated to `J ⊆ Fin flag.rank`. -/
noncomputable def stdParabolic {B : V →ₗ[E] V →ₛₗ[σ.toRingHom] E}
    (flag : MaxIsotropicFlag B) (J : Set (Fin flag.rank))
    (R : Type*) [CommRing R] [Algebra F R] : Subgroup (UnitaryPoints B R) where
  carrier := {g | ∀ k ∈ J, StabilizesSubspace (F := F) B R (flag.space k) g}
  one_mem' _ _ := ⟨le_rfl, le_rfl⟩
  mul_mem' h₁ h₂ k hk :=
    ⟨(h₂ k hk).1.trans (Submodule.comap_mono (h₁ k hk).1),
     (h₁ k hk).2.trans (Submodule.comap_mono (h₂ k hk).2)⟩
  inv_mem' h k hk := ⟨(h k hk).2, (h k hk).1⟩

/-- The isotropic block `X_{J, k}` cut out in `flag` by a subset `J`. -/
def xBlock {B : V →ₗ[E] V →ₛₗ[σ.toRingHom] E} {flag : MaxIsotropicFlag B}
    (S : HyperbolicSplitting flag) (J : Set (Fin flag.rank)) (k : Fin flag.rank) :
    Submodule E V :=
  Submodule.span E (S.x '' {a : Fin flag.rank | ∀ j ∈ J, a ≤ j ↔ k ≤ j})

/-- The dual isotropic block `Y_{J, k}` cut out in `S` by a subset `J`. -/
def yBlock {B : V →ₗ[E] V →ₛₗ[σ.toRingHom] E} {flag : MaxIsotropicFlag B}
    (S : HyperbolicSplitting flag) (J : Set (Fin flag.rank)) (k : Fin flag.rank) :
    Submodule E V :=
  Submodule.span E (S.y '' {a : Fin flag.rank | ∀ j ∈ J, a ≤ j ↔ k ≤ j})

/-- The central Hermitian block `C_J` of the standard Levi `M_J`. -/
def centralBlock {B : V →ₗ[E] V →ₛₗ[σ.toRingHom] E} {flag : MaxIsotropicFlag B}
    (S : HyperbolicSplitting flag) (J : Set (Fin flag.rank)) : Submodule E V :=
  orthSubmodule B
    (Submodule.span E (S.x '' {a : Fin flag.rank | ∃ j ∈ J, a ≤ j} ∪
      S.y '' {a : Fin flag.rank | ∃ j ∈ J, a ≤ j}))

/-- The standard Levi subgroup `M_J(R)` of `P_J(R)`. -/
noncomputable def stdLevi {B : V →ₗ[E] V →ₛₗ[σ.toRingHom] E} {flag : MaxIsotropicFlag B}
    (S : HyperbolicSplitting flag) (J : Set (Fin flag.rank))
    (R : Type*) [CommRing R] [Algebra F R] : Subgroup (UnitaryPoints B R) where
  carrier := {g |
    (∀ k ∈ J, StabilizesSubspace (F := F) B R (xBlock S J k) g ∧
      StabilizesSubspace (F := F) B R (yBlock S J k) g) ∧
    StabilizesSubspace (F := F) B R (centralBlock S J) g}
  one_mem' := ⟨fun _ _ => ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩, ⟨le_rfl, le_rfl⟩⟩
  mul_mem' h₁ h₂ :=
    ⟨fun k hk =>
      ⟨⟨(h₂.1 k hk).1.1.trans (Submodule.comap_mono (h₁.1 k hk).1.1),
        (h₁.1 k hk).1.2.trans (Submodule.comap_mono (h₂.1 k hk).1.2)⟩,
       ⟨(h₂.1 k hk).2.1.trans (Submodule.comap_mono (h₁.1 k hk).2.1),
        (h₁.1 k hk).2.2.trans (Submodule.comap_mono (h₂.1 k hk).2.2)⟩⟩,
     ⟨h₂.2.1.trans (Submodule.comap_mono h₁.2.1),
      h₁.2.2.trans (Submodule.comap_mono h₂.2.2)⟩⟩
  inv_mem' h :=
    ⟨fun k hk => ⟨⟨(h.1 k hk).1.2, (h.1 k hk).1.1⟩, ⟨(h.1 k hk).2.2, (h.1 k hk).2.1⟩⟩,
     ⟨h.2.2, h.2.1⟩⟩

/-- The unipotent radical `U_J(R)` of the standard parabolic subgroup `P_J(R)`. -/
def stdUnipotentSet {B : V →ₗ[E] V →ₛₗ[σ.toRingHom] E}
    (flag : MaxIsotropicFlag B) (J : Set (Fin flag.rank))
    (R : Type*) [CommRing R] [Algebra F R] : Set (UnitaryPoints B R) :=
  {g | g ∈ stdParabolic (F := F) flag J R ∧
    (∀ k ∈ J, ActsTriviallyMod (F := F) B R (flag.space k)
      (⨆ j ∈ {j ∈ J | j < k}, flag.space j) g) ∧
    ActsTriviallyMod (F := F) B R (orthSubmodule B (⨆ k ∈ J, flag.space k))
      (⨆ k ∈ J, flag.space k) g ∧
    (∀ k ∈ J, ActsTriviallyMod (F := F) B R
      (orthSubmodule B (⨆ j ∈ {j ∈ J | j < k}, flag.space j))
      (orthSubmodule B (flag.space k)) g)}

/-- Maximality among compact subgroups of a topological group. -/
def IsMaximalCompact {G : Type*} [Group G] (τ : TopologicalSpace G) (K : Subgroup G) : Prop :=
  @IsCompact G τ (K : Set G) ∧
    ∀ L : Subgroup G, @IsCompact G τ (L : Set G) → K ≤ L → L = K

end UnitarySetup

section AdelicGoodCompact

variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E ≃ₐ[F] E}
variable {V : Type*} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]

/-- Projection `A_F →ₐ[F] F_v` to the completion at an infinite place `v`. -/
def infPlaceAlgHom (v : InfinitePlace F) : AdeleRing (𝓞 F) F →ₐ[F] v.Completion where
  toFun a := a.1 v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Projection `A_F →ₐ[F] F_v` to the completion at a finite place `v`. -/
def finPlaceAlgHom (v : HeightOneSpectrum (𝓞 F)) :
    AdeleRing (𝓞 F) F →ₐ[F] v.adicCompletion F where
  toFun a := a.2 v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Decomposability `K = ∏_v K_v` of an adelic subgroup over all places of `F`. -/
def IsDecomposableSubgroup (B : V →ₗ[E] V →ₛₗ[σ.toRingHom] E)
    (K : Subgroup (UnitaryPoints (F := F) B (AdeleRing (𝓞 F) F))) : Prop :=
  ∃ (Kinf : ∀ v : InfinitePlace F, Subgroup (UnitaryPoints (F := F) B v.Completion))
    (Kfin : ∀ v : HeightOneSpectrum (𝓞 F),
      Subgroup (UnitaryPoints (F := F) B (v.adicCompletion F))),
    ∀ g : UnitaryPoints (F := F) B (AdeleRing (𝓞 F) F),
      g ∈ K ↔
        (∀ (v : InfinitePlace F) (gv : UnitaryPoints (F := F) B v.Completion),
          ProjectsAlong (F := F) B (infPlaceAlgHom v) g gv → gv ∈ Kinf v) ∧
        (∀ (v : HeightOneSpectrum (𝓞 F))
            (gv : UnitaryPoints (F := F) B (v.adicCompletion F)),
          ProjectsAlong (F := F) B (finPlaceAlgHom v) g gv → gv ∈ Kfin v)

/-- A good maximal compact subgroup `K = ∏_v K_v` of `U(V)(A_F)` with respect to `(P₀, M₀)`,
following Moeglin-Waldspurger, Section I.1.4. -/
def IsGoodMaximalCompact (B : V →ₗ[E] V →ₛₗ[σ.toRingHom] E)
    {flag : MaxIsotropicFlag B} (S : HyperbolicSplitting flag)
    (K : Subgroup (UnitaryPoints (F := F) B (AdeleRing (𝓞 F) F))) : Prop :=
  IsDecomposableSubgroup (F := F) B K ∧
  IsMaximalCompact (unitaryTopology (F := F) B (AdeleRing (𝓞 F) F)) K ∧
  (∀ g : UnitaryPoints (F := F) B (AdeleRing (𝓞 F) F),
    ∃ p ∈ stdParabolic (F := F) flag Set.univ (AdeleRing (𝓞 F) F),
      ∃ k ∈ K, g = p * k) ∧
  (∀ (J : Set (Fin flag.rank)) (g : UnitaryPoints (F := F) B (AdeleRing (𝓞 F) F)),
    g ∈ stdParabolic (F := F) flag J (AdeleRing (𝓞 F) F) → g ∈ K →
      ∃ m ∈ stdLevi (F := F) S J (AdeleRing (𝓞 F) F), m ∈ K ∧
        ∃ u ∈ stdUnipotentSet (F := F) flag J (AdeleRing (𝓞 F) F), u ∈ K ∧ g = m * u) ∧
  (∀ J : Set (Fin flag.rank),
    IsMaximalCompact
      (@TopologicalSpace.induced _ _ Subtype.val
        (unitaryTopology (F := F) B (AdeleRing (𝓞 F) F)))
      (K.subgroupOf (stdLevi (F := F) S J (AdeleRing (𝓞 F) F))))

end AdelicGoodCompact

theorem main :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E],
      Module.finrank F E = 2 →
      ∀ (σ : E ≃ₐ[F] E), σ ≠ AlgEquiv.refl →
      ∀ (V : Type) [AddCommGroup V] [Module F V] [Module E V]
        [IsScalarTower F E V] [FiniteDimensional E V]
        (B : V →ₗ[E] V →ₛₗ[σ.toRingHom] E), IsHermitianSpace B →
      ∀ (e : V), B e e = 1 →
      let V' : Submodule E V := orthSubmodule B (Submodule.span E {e})
      let B' : V' →ₗ[E] V' →ₛₗ[σ.toRingHom] E := B.domRestrict₁₂ V' V'
      ∀ (flag' : MaxIsotropicFlag B') (flag : MaxIsotropicFlag B),
        (∀ i : Fin flag'.rank, ∃ j : Fin flag.rank,
          flag.space j = (flag'.space i).map V'.subtype) →
      ∀ (S' : HyperbolicSplitting flag')
        (K' : Subgroup (UnitaryPoints (F := F) B' (AdeleRing (𝓞 F) F))),
        IsGoodMaximalCompact (F := F) B' S' K' →
        ∃ (S : HyperbolicSplitting flag)
          (K : Subgroup (UnitaryPoints (F := F) B (AdeleRing (𝓞 F) F))),
          IsGoodMaximalCompact (F := F) B S K ∧
          ∀ g' ∈ K', ∃ g ∈ K, IsOrthImage (F := F) B e (AdeleRing (𝓞 F) F) g' g := by
  sorry

end OMA.S_mo_390834
