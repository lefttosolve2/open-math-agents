import Mathlib.Algebra.Field.Defs
import Mathlib.Combinatorics.Quiver.Path
import Mathlib.Data.Fintype.Defs
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# Injective morphisms between preprojective representations

Source: https://mathoverflow.net/questions/346266 (zototo, 2019-11-16; CC BY-SA).

Let `Q` be a finite acyclic quiver over a field `K`. The question asks whether, for every
finite-dimensional preprojective representation `P` of `Q` and every `r ≥ 0`, there exist
`s ≥ r` and a preprojective representation `P'` together with an injective morphism
`P → τ⁻ˢ P'`, where `τ` and `τ⁻` are the Auslander-Reiten translates.

Conventions:
* As indicated by the post's case distinction between wild quivers and affine (Euclidean)
  quivers (noting `A_n^{(1)}` and asking about the remaining affine types), `Q` is a finite,
  nonempty, connected, acyclic quiver that is not of finite representation type over `K`
  (for Dynkin quivers, `τ⁻ˢ` vanishes identically for all sufficiently large `s`, so no nonzero
  representation can embed in `τ⁻ˢ P'`).
* Representations are finite-dimensional `K`-linear representations of `Q`; morphisms are
  families of `K`-linear maps commuting with all arrows, and a morphism is injective when each
  vertex component is injective.
* Since the path algebra `KQ` of a finite acyclic quiver is hereditary, the Auslander-Reiten
  translates `τ` and `τ⁻` are given intrinsically (up to isomorphism, independently of the
  chosen resolution) via the Nakayama functor `ν = D ∘ Hom_{KQ}(-, KQ)` and inverse Nakayama
  functor `ν⁻¹ = Hom_{KQ}(D(KQ), -)`: for a short exact projective resolution
  `0 → P₁ → P₀ → M → 0`, `τ M = ker (ν P₁ → ν P₀)`, and for a short exact injective
  coresolution `0 → M → I₀ → I₁ → 0`, `τ⁻ M = coker (ν⁻¹ I₀ → ν⁻¹ I₁)`.
* A finite-dimensional representation `P` is preprojective if `τⁿ P = 0` for some `n : ℕ`
  (equivalently, every indecomposable direct summand of `P` lies in the preprojective orbit
  `τ⁻ᵏ P(v)` of an indecomposable projective representation).
-/

namespace OMA.S_mo_346266

/-- A finite quiver is acyclic if every closed directed path has length zero. -/
def IsAcyclic (V : Type) [Quiver.{0} V] : Prop :=
  ∀ (v : V) (p : Quiver.Path v v), p.length = 0

/-- A quiver is connected if its underlying undirected graph is connected. -/
def IsConnectedQuiver (V : Type) [Quiver.{0} V] : Prop :=
  ∀ u v : V, Relation.ReflTransGen (fun a b : V => Nonempty (a ⟶ b) ∨ Nonempty (b ⟶ a)) u v

/-- A `K`-linear representation of a quiver on vertex type `V`. -/
structure Rep (K : Type) [Field K] (V : Type) [Quiver.{0} V] where
  obj : V → Type
  [addCommGroup : ∀ v, AddCommGroup (obj v)]
  [module : ∀ v, Module K (obj v)]
  map : ∀ {u v : V}, (u ⟶ v) → (obj u →ₗ[K] obj v)

instance instRepAddCommGroup {K : Type} [Field K] {V : Type} [Quiver.{0} V]
    (M : Rep K V) (v : V) : AddCommGroup (M.obj v) :=
  M.addCommGroup v

instance instRepModule {K : Type} [Field K] {V : Type} [Quiver.{0} V]
    (M : Rep K V) (v : V) : Module K (M.obj v) :=
  M.module v

/-- A representation is finite-dimensional if every vertex space is finite-dimensional over `K`. -/
def Rep.IsFiniteDim {K : Type} [Field K] {V : Type} [Quiver.{0} V] (M : Rep K V) : Prop :=
  ∀ v : V, Module.Finite K (M.obj v)

/-- A representation is zero if every vertex space is a subsingleton. -/
def Rep.IsZero {K : Type} [Field K] {V : Type} [Quiver.{0} V] (M : Rep K V) : Prop :=
  ∀ v : V, Subsingleton (M.obj v)

/-- A morphism of `K`-linear quiver representations. -/
structure Hom {K : Type} [Field K] {V : Type} [Quiver.{0} V] (M N : Rep K V) where
  app : ∀ v : V, M.obj v →ₗ[K] N.obj v
  naturality : ∀ {u v : V} (a : u ⟶ v), (N.map a).comp (app u) = (app v).comp (M.map a)

namespace Hom

variable {K : Type} [Field K] {V : Type} [Quiver.{0} V]

/-- Identity morphism of a representation. -/
def id (M : Rep K V) : Hom M M where
  app _ := LinearMap.id
  naturality _ := rfl

/-- Composition of morphisms of representations. -/
def comp {L M N : Rep K V} (g : Hom M N) (f : Hom L M) : Hom L N where
  app v := (g.app v).comp (f.app v)
  naturality a :=
    LinearMap.ext fun x =>
      (LinearMap.congr_fun (g.naturality a) (f.app _ x)).trans
        (congrArg (g.app _) (LinearMap.congr_fun (f.naturality a) x))

/-- A morphism is injective if each vertex linear map is injective. -/
def Injective {M N : Rep K V} (f : Hom M N) : Prop :=
  ∀ v : V, Function.Injective (f.app v)

/-- A morphism is surjective if each vertex linear map is surjective. -/
def Surjective {M N : Rep K V} (f : Hom M N) : Prop :=
  ∀ v : V, Function.Surjective (f.app v)

instance instZero (M N : Rep K V) : Zero (Hom M N) where
  zero := ⟨fun _ => 0, fun _ => LinearMap.ext fun _ => map_zero (N.map _)⟩

instance instAdd (M N : Rep K V) : Add (Hom M N) where
  add f g :=
    ⟨fun v => f.app v + g.app v, fun a =>
      LinearMap.ext fun x =>
        (map_add (N.map a) (f.app _ x) (g.app _ x)).trans
          (congrArg₂ (· + ·) (LinearMap.congr_fun (f.naturality a) x)
            (LinearMap.congr_fun (g.naturality a) x))⟩

instance instNeg (M N : Rep K V) : Neg (Hom M N) where
  neg f :=
    ⟨fun v => -f.app v, fun a =>
      LinearMap.ext fun x =>
        (map_neg (N.map a) (f.app _ x)).trans
          (congrArg Neg.neg (LinearMap.congr_fun (f.naturality a) x))⟩

instance instSMul (M N : Rep K V) : SMul K (Hom M N) where
  smul c f :=
    ⟨fun v => c • f.app v, fun a =>
      LinearMap.ext fun x =>
        (map_smul (N.map a) c (f.app _ x)).trans
          (congrArg (c • ·) (LinearMap.congr_fun (f.naturality a) x))⟩

instance instSub (M N : Rep K V) : Sub (Hom M N) where
  sub f g := f + (-g)

instance instNSMul (M N : Rep K V) : SMul ℕ (Hom M N) where
  smul n f :=
    ⟨fun v => n • f.app v, fun a =>
      LinearMap.ext fun x =>
        (map_nsmul (N.map a) n (f.app _ x)).trans
          (congrArg (n • ·) (LinearMap.congr_fun (f.naturality a) x))⟩

instance instZSMul (M N : Rep K V) : SMul ℤ (Hom M N) where
  smul n f :=
    ⟨fun v => n • f.app v, fun a =>
      LinearMap.ext fun x =>
        (map_zsmul (N.map a) n (f.app _ x)).trans
          (congrArg (n • ·) (LinearMap.congr_fun (f.naturality a) x))⟩

instance instAddCommGroup (M N : Rep K V) : AddCommGroup (Hom M N) :=
  Function.Injective.addCommGroup Hom.app
    (fun f g h => match f, g, h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl)
    rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun f g => funext fun v => (sub_eq_add_neg (f.app v) (g.app v)).symm)
    (fun _ _ => rfl)
    (fun _ _ => rfl)

instance instModule (M N : Rep K V) : Module K (Hom M N) :=
  Function.Injective.module K
    { toFun := Hom.app, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun f g h => match f, g, h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl)
    (fun _ _ => rfl)

/-- Kernel subrepresentation of a morphism `f : M → N`. -/
def ker {M N : Rep K V} (f : Hom M N) : Rep K V where
  obj v := LinearMap.ker (f.app v)
  map a :=
    (M.map a).restrict fun x hx =>
      (LinearMap.mem_ker).2 <|
        (LinearMap.congr_fun (f.naturality a) x).symm.trans
          ((congrArg (N.map a) hx).trans (map_zero (N.map a)))

/-- Cokernel quotient representation of a morphism `f : M → N`. -/
def coker {M N : Rep K V} (f : Hom M N) : Rep K V where
  obj v := N.obj v ⧸ LinearMap.range (f.app v)
  map a :=
    Submodule.mapQ (LinearMap.range (f.app _)) (LinearMap.range (f.app _)) (N.map a)
      (fun _ ⟨x, hx⟩ =>
        ⟨M.map a x, ((LinearMap.congr_fun (f.naturality a) x).symm.trans (congrArg (N.map a) hx))⟩)

end Hom

/-- An isomorphism of quiver representations. -/
structure RepIso {K : Type} [Field K] {V : Type} [Quiver.{0} V] (M N : Rep K V) where
  toHom : Hom M N
  invHom : Hom N M
  left_inv : invHom.comp toHom = Hom.id M
  right_inv : toHom.comp invHom = Hom.id N

/-- Direct sum of two quiver representations. -/
def directSum {K : Type} [Field K] {V : Type} [Quiver.{0} V] (M N : Rep K V) : Rep K V where
  obj v := M.obj v × N.obj v
  map a := (M.map a).prodMap (N.map a)

/-- Short exactness of `0 → L →^f M →^g N → 0`. -/
def ShortExact {K : Type} [Field K] {V : Type} [Quiver.{0} V]
    {L M N : Rep K V} (f : Hom L M) (g : Hom M N) : Prop :=
  f.Injective ∧ g.Surjective ∧ ∀ v : V, LinearMap.range (f.app v) = LinearMap.ker (g.app v)

/-- A representation is indecomposable if it is nonzero and has no nontrivial direct-sum split. -/
def Rep.IsIndecomposable {K : Type} [Field K] {V : Type} [Quiver.{0} V] (M : Rep K V) : Prop :=
  ¬ M.IsZero ∧
    ∀ A B : Rep K V, Nonempty (RepIso M (directSum A B)) → A.IsZero ∨ B.IsZero

/-- A quiver has finite representation type over `K` if there are only finitely many isomorphism
classes of finite-dimensional indecomposable representations. -/
def IsRepresentationFinite (K : Type) [Field K] (V : Type) [Quiver.{0} V] : Prop :=
  ∃ (n : ℕ) (F : Fin n → Rep K V),
    ∀ M : Rep K V, M.IsFiniteDim → M.IsIndecomposable → ∃ i : Fin n, Nonempty (RepIso M (F i))

/-- A finite-dimensional representation is projective if morphisms from it lift along every
surjective morphism of finite-dimensional representations. -/
def IsProjective {K : Type} [Field K] {V : Type} [Quiver.{0} V] (P : Rep K V) : Prop :=
  P.IsFiniteDim ∧
    ∀ ⦃A B : Rep K V⦄ (p : Hom A B) (f : Hom P B),
      A.IsFiniteDim → B.IsFiniteDim → p.Surjective → ∃ g : Hom P A, p.comp g = f

/-- A finite-dimensional representation is injective if morphisms into it extend along every
injective morphism of finite-dimensional representations. -/
def IsInjective {K : Type} [Field K] {V : Type} [Quiver.{0} V] (I : Rep K V) : Prop :=
  I.IsFiniteDim ∧
    ∀ ⦃A B : Rep K V⦄ (i : Hom A B) (f : Hom A I),
      A.IsFiniteDim → B.IsFiniteDim → i.Injective → ∃ g : Hom B I, g.comp i = f

/-- Standard indecomposable projective representation `P(v) = KQ e_v` at vertex `v`. -/
noncomputable def projRep (K : Type) [Field K] (V : Type) [Quiver.{0} V] (v : V) : Rep K V where
  obj w := Quiver.Path v w →₀ K
  map a := Finsupp.lmapDomain K K fun p => p.cons a

/-- Precomposition morphism `P(w) → P(u)` induced by an arrow `a : u ⟶ w`. -/
noncomputable def projPrecomp {K : Type} [Field K] {V : Type} [Quiver.{0} V]
    {u w : V} (a : u ⟶ w) : Hom (projRep K V w) (projRep K V u) where
  app _ := Finsupp.lmapDomain K K fun q => (Quiver.Hom.toPath a).comp q
  naturality {x _} c :=
    (Finsupp.lmapDomain_comp K K (fun q : Quiver.Path w x => (Quiver.Hom.toPath a).comp q)
        (fun p => p.cons c)).symm.trans
      (Finsupp.lmapDomain_comp K K (fun p : Quiver.Path w x => p.cons c)
        (fun q => (Quiver.Hom.toPath a).comp q))

/-- Standard indecomposable injective representation `I(v) = D(e_v KQ)` at vertex `v`. -/
noncomputable def injRep (K : Type) [Field K] (V : Type) [Quiver.{0} V] (v : V) : Rep K V where
  obj w := Module.Dual K (Quiver.Path w v →₀ K)
  map a := LinearMap.dualMap (Finsupp.lmapDomain K K fun p => (Quiver.Hom.toPath a).comp p)

/-- Postcomposition morphism `I(w) → I(u)` induced by an arrow `a : u ⟶ w`. -/
noncomputable def injPostcomp {K : Type} [Field K] {V : Type} [Quiver.{0} V]
    {u w : V} (a : u ⟶ w) : Hom (injRep K V w) (injRep K V u) where
  app _ := LinearMap.dualMap (Finsupp.lmapDomain K K fun p => p.cons a)
  naturality {_ y} c :=
    LinearMap.ext fun (φ : Module.Dual K _) =>
      LinearMap.ext fun x =>
        congrArg (fun z => φ z) <|
          (@Finsupp.mapDomain_comp _ _ _ _ _ x
              (fun p : Quiver.Path y u => (Quiver.Hom.toPath c).comp p)
              (fun p => p.cons a)).symm.trans
            (@Finsupp.mapDomain_comp _ _ _ _ _ x
              (fun p : Quiver.Path y u => p.cons a)
              (fun p => (Quiver.Hom.toPath c).comp p))

/-- Postcomposition `Hom M N₁ →ₗ[K] Hom M N₂` induced by `h : Hom N₁ N₂`. -/
def postcompLinear {K : Type} [Field K] {V : Type} [Quiver.{0} V]
    (M : Rep K V) {N₁ N₂ : Rep K V} (h : Hom N₁ N₂) : Hom M N₁ →ₗ[K] Hom M N₂ where
  toFun g := h.comp g
  map_add' g₁ g₂ :=
    (Hom.mk.injEq _ _ _ _).mpr <|
      funext fun v => LinearMap.ext fun x => map_add (h.app v) (g₁.app v x) (g₂.app v x)
  map_smul' c g :=
    (Hom.mk.injEq _ _ _ _).mpr <|
      funext fun v => LinearMap.ext fun x => map_smul (h.app v) c (g.app v x)

/-- Precomposition `Hom M₂ N →ₗ[K] Hom M₁ N` induced by `h : Hom M₁ M₂`. -/
def precompLinear {K : Type} [Field K] {V : Type} [Quiver.{0} V]
    {M₁ M₂ : Rep K V} (h : Hom M₁ M₂) (N : Rep K V) : Hom M₂ N →ₗ[K] Hom M₁ N where
  toFun g := g.comp h
  map_add' _ _ := (Hom.mk.injEq _ _ _ _).mpr rfl
  map_smul' _ _ := (Hom.mk.injEq _ _ _ _).mpr rfl

/-- The Nakayama functor `ν(M) = D Hom_{KQ}(M, KQ)` on objects. -/
noncomputable def nakayama {K : Type} [Field K] {V : Type} [Quiver.{0} V] (M : Rep K V) :
    Rep K V where
  obj v := Module.Dual K (Hom M (projRep K V v))
  map a := LinearMap.dualMap (postcompLinear M (projPrecomp a))

/-- The Nakayama functor `ν` on morphisms. -/
noncomputable def nakayamaMap {K : Type} [Field K] {V : Type} [Quiver.{0} V]
    {M N : Rep K V} (f : Hom M N) : Hom (nakayama M) (nakayama N) where
  app v := LinearMap.dualMap (precompLinear f (projRep K V v))
  naturality _ :=
    LinearMap.ext fun (Λ : Module.Dual K _) =>
      LinearMap.ext fun _ => congrArg (fun z => Λ z) ((Hom.mk.injEq _ _ _ _).mpr rfl)

/-- The inverse Nakayama functor `ν⁻¹(M) = Hom_{KQ}(D(KQ), M)` on objects. -/
noncomputable def invNakayama {K : Type} [Field K] {V : Type} [Quiver.{0} V] (M : Rep K V) :
    Rep K V where
  obj v := Hom (injRep K V v) M
  map a := precompLinear (injPostcomp a) M

/-- The inverse Nakayama functor `ν⁻¹` on morphisms. -/
noncomputable def invNakayamaMap {K : Type} [Field K] {V : Type} [Quiver.{0} V]
    {M N : Rep K V} (f : Hom M N) : Hom (invNakayama M) (invNakayama N) where
  app v := postcompLinear (injRep K V v) f
  naturality _ := LinearMap.ext fun _ => (Hom.mk.injEq _ _ _ _).mpr rfl

/-- Auslander-Reiten translate `N ≅ τ M` for a finite-dimensional representation `M` of an acyclic
quiver: `N` is isomorphic to `ker (ν f)` for a short exact projective resolution
`0 → P₁ →^f P₀ →^g M → 0`. -/
def IsARTranslate {K : Type} [Field K] {V : Type} [Quiver.{0} V] (M N : Rep K V) : Prop :=
  M.IsFiniteDim ∧ N.IsFiniteDim ∧
    ∃ (P₁ P₀ : Rep K V) (f : Hom P₁ P₀) (g : Hom P₀ M),
      IsProjective P₁ ∧ IsProjective P₀ ∧ ShortExact f g ∧
        Nonempty (RepIso N (Hom.ker (nakayamaMap f)))

/-- Inverse Auslander-Reiten translate `N ≅ τ⁻ M` for a finite-dimensional representation `M` of an
acyclic quiver: `N` is isomorphic to `coker (ν⁻¹ g)` for a short exact injective coresolution
`0 → M →^f I₀ →^g I₁ → 0`. -/
def IsInvARTranslate {K : Type} [Field K] {V : Type} [Quiver.{0} V] (M N : Rep K V) : Prop :=
  M.IsFiniteDim ∧ N.IsFiniteDim ∧
    ∃ (I₀ I₁ : Rep K V) (f : Hom M I₀) (g : Hom I₀ I₁),
      IsInjective I₀ ∧ IsInjective I₁ ∧ ShortExact f g ∧
        Nonempty (RepIso N (Hom.coker (invNakayamaMap g)))

/-- Iterated Auslander-Reiten translate `N ≅ τⁿ M`. -/
def IsIterARTranslate {K : Type} [Field K] {V : Type} [Quiver.{0} V] :
    ℕ → Rep K V → Rep K V → Prop
  | 0, M, N => M.IsFiniteDim ∧ N.IsFiniteDim ∧ Nonempty (RepIso M N)
  | n + 1, M, N => ∃ L : Rep K V, IsIterARTranslate n M L ∧ IsARTranslate L N

/-- Iterated inverse Auslander-Reiten translate `N ≅ τ⁻ⁿ M`. -/
def IsIterInvARTranslate {K : Type} [Field K] {V : Type} [Quiver.{0} V] :
    ℕ → Rep K V → Rep K V → Prop
  | 0, M, N => M.IsFiniteDim ∧ N.IsFiniteDim ∧ Nonempty (RepIso M N)
  | n + 1, M, N => ∃ L : Rep K V, IsIterInvARTranslate n M L ∧ IsInvARTranslate L N

/-- A finite-dimensional representation `P` is preprojective if `τⁿ P = 0` for some `n : ℕ`. -/
def IsPreprojective {K : Type} [Field K] {V : Type} [Quiver.{0} V] (P : Rep K V) : Prop :=
  P.IsFiniteDim ∧ ∃ (n : ℕ) (Z : Rep K V), IsIterARTranslate n P Z ∧ Z.IsZero

/-- For every finite connected acyclic quiver not of finite representation type over a field `K`,
every finite-dimensional preprojective representation `P`, and every `r ≥ 0`, there exist `s ≥ r`,
a preprojective representation `P'`, and an injective morphism `P → τ⁻ˢ P'`. -/
theorem main :
    ∀ (K : Type) [Field K] (V : Type) [Fintype V] [Nonempty V] [Quiver.{0} V]
      [∀ u v : V, Fintype (u ⟶ v)],
      IsAcyclic V →
      IsConnectedQuiver V →
      ¬ IsRepresentationFinite K V →
      ∀ P : Rep K V, IsPreprojective P →
      ∀ r : ℕ, ∃ (s : ℕ) (P' T : Rep K V) (f : Hom P T),
        r ≤ s ∧ IsPreprojective P' ∧ IsIterInvARTranslate s P' T ∧ f.Injective := by
  sorry

end OMA.S_mo_346266
