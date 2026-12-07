import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Sets.Opens

/-!
# Fiber Bundle with a perfect bilinear map

Source: https://mathoverflow.net/questions/207544

Let `π : X → Y` be a double cover of Riemann surfaces with canonical deck involution `σ : X → X`,
and let `E` be a holomorphic `SL_n`-bundle on `X`. Consider a perfect `𝒪_Y`-bilinear pairing of
sheaves `ψ : π_* E × π_* E → π_* 𝒪_X` satisfying `ψ(a v, w) = ψ(v, σ(a) w)` and
`ψ(v, w) = σ(ψ(w, v))` for local holomorphic functions `a` of `π_* 𝒪_X` and local holomorphic
sections `v, w` of `π_* E`. The first question asks whether the existence of such a pairing is
equivalent to the existence of a perfect holomorphic bilinear form on `E`.

We model compact Riemann surfaces as compact connected Hausdorff second-countable one-dimensional
complex manifolds, a double cover as a holomorphic two-sheeted covering `p : X → Y` with its
fixed-point-free holomorphic deck involution `σ : X → X`, and a holomorphic `SL_n`-bundle as a
complex-analytic rank-`n` vector bundle equipped with a nowhere-vanishing holomorphic volume form
trivializing `⋀^n E`. Because `π_* E` has `𝒪_Y`-rank `2 n` while `ℋom_{𝒪_Y}(π_* E, π_* 𝒪_X)` has
`𝒪_Y`-rank `4 n`, perfectness of `ψ` is formalized canonically as a sheaf isomorphism from `π_* E`
to the sheaf of `σ`-semilinear `π_* 𝒪_X`-module homomorphisms `π_* E → π_* 𝒪_X` (with `ψ` linear
over `π_* 𝒪_X` in the first variable and hence `σ`-semilinear in the second, which has the same
existence condition as requiring `Tr_{X/Y} ∘ ψ : π_* E × π_* E → 𝒪_Y` to be a perfect
`𝒪_Y`-bilinear pairing). A perfect bilinear form on `E` is an `𝒪_X`-bilinear sheaf pairing
`E × E → 𝒪_X` inducing a sheaf isomorphism `E ≃ ℋom_{𝒪_X}(E, 𝒪_X)`.
-/

namespace OMA.S_mo_207544

open Bundle ContDiff Manifold TopologicalSpace

/-- Extension of a section defined on a subset `U ⊆ X` by `0` outside `U`. -/
noncomputable def extendByZero {X : Type*} {A : X → Type*} [∀ x, Zero (A x)]
    {U : Set X} (s : ∀ x : U, A x.1) (x : X) : A x :=
  open scoped Classical in if h : x ∈ U then s ⟨x, h⟩ else 0

/-- A holomorphic function `f ∈ 𝒪_X(U)` on an open subset `U` of a Riemann surface `X`. -/
structure HoloFun (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] (U : Opens X) where
  toFun : U → ℂ
  holo' : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (extendByZero toFun) U

/-- Pointwise addition of holomorphic functions on `U`. -/
noncomputable instance instAddHoloFun {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {U : Opens X} : Add (HoloFun X U) where
  add f g :=
    { toFun := fun x => f.toFun x + g.toFun x
      holo' :=
        ((differentiable_fst.add differentiable_snd).mdifferentiable.comp_mdifferentiableOn
        (f.holo'.prodMk_space g.holo')).congr (fun _ hx =>
        (dif_pos hx).trans (congrArg₂ (· + ·) (dif_pos (t := fun h => f.toFun ⟨_, h⟩) hx).symm
          (dif_pos (t := fun h => g.toFun ⟨_, h⟩) hx).symm)) }

/-- Pointwise multiplication of holomorphic functions on `U`. -/
noncomputable instance instMulHoloFun {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {U : Opens X} : Mul (HoloFun X U) where
  mul f g :=
    { toFun := fun x => f.toFun x * g.toFun x
      holo' :=
        ((differentiable_fst.mul differentiable_snd).mdifferentiable.comp_mdifferentiableOn
        (f.holo'.prodMk_space g.holo')).congr (fun _ hx =>
        (dif_pos hx).trans (congrArg₂ (· * ·) (dif_pos (t := fun h => f.toFun ⟨_, h⟩) hx).symm
          (dif_pos (t := fun h => g.toFun ⟨_, h⟩) hx).symm)) }

/-- Restriction of a holomorphic function along an inclusion of open sets `V ≤ U`. -/
def HoloFun.restrict {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {V U : Opens X} (hVU : V ≤ U) (f : HoloFun X U) : HoloFun X V where
  toFun x := f.toFun ⟨x.1, hVU x.2⟩
  holo' := (f.holo'.mono hVU).congr (fun _ hx =>
    (dif_pos hx).trans (@Eq.symm ℂ _ _ (dif_pos (hVU hx))))

/-- Pullback of a holomorphic function along a holomorphic map `φ : X → Z` mapping `V` into `U`. -/
def HoloFun.pullback {X Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] {V : Opens X} {U : Opens Z}
    {φ : X → Z} (hφ : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) φ) (hVU : Set.MapsTo φ V U)
    (f : HoloFun Z U) : HoloFun X V where
  toFun x := f.toFun ⟨φ x.1, hVU x.2⟩
  holo' := (f.holo'.comp hφ.mdifferentiableOn hVU).congr (fun _ hx =>
    (dif_pos hx).trans (@Eq.symm ℂ _ _ (dif_pos (hVU hx))))

/-- A holomorphic section `s ∈ H⁰(U, E)` of a rank-`n` holomorphic vector bundle `E` over an open
subset `U` of `X`. -/
structure HoloSection (n : ℕ) {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (E : X → Type*) [TopologicalSpace (TotalSpace (Fin n → ℂ) E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x : X, TopologicalSpace (E x)]
    [FiberBundle (Fin n → ℂ) E] (U : Opens X) where
  toFun : ∀ x : U, E x.1
  holo' : MDifferentiableOn 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, Fin n → ℂ))
    (fun x => TotalSpace.mk' (Fin n → ℂ) x (extendByZero toFun x)) U

/-- Restriction of a holomorphic section along `V ≤ U`. -/
def HoloSection.restrict {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {E : X → Type*} [TopologicalSpace (TotalSpace (Fin n → ℂ) E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x : X, TopologicalSpace (E x)]
    [FiberBundle (Fin n → ℂ) E] {V U : Opens X} (hVU : V ≤ U)
    (s : HoloSection n E U) : HoloSection n E V where
  toFun x := s.toFun ⟨x.1, hVU x.2⟩
  holo' := (s.holo'.mono hVU).congr (fun x hx =>
    congrArg (TotalSpace.mk' (Fin n → ℂ) x)
      ((dif_pos hx).trans (@Eq.symm (E x) _ _ (dif_pos (hVU hx)))))

/-- Predicate saying `t` is the pointwise sum of sections `s₁` and `s₂` on `U`. -/
def HoloSection.IsAdd {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {E : X → Type*} [TopologicalSpace (TotalSpace (Fin n → ℂ) E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x : X, TopologicalSpace (E x)]
    [FiberBundle (Fin n → ℂ) E] {U : Opens X}
    (s₁ s₂ t : HoloSection n E U) : Prop :=
  ∀ x : U, t.toFun x = s₁.toFun x + s₂.toFun x

/-- Predicate saying `t` is the pointwise scalar multiple `a • s` on `U`. -/
def HoloSection.IsSMul {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {E : X → Type*} [TopologicalSpace (TotalSpace (Fin n → ℂ) E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x : X, TopologicalSpace (E x)]
    [FiberBundle (Fin n → ℂ) E] {U : Opens X}
    (a : HoloFun X U) (s t : HoloSection n E U) : Prop :=
  ∀ x : U, t.toFun x = a.toFun x • s.toFun x

/-- A holomorphic `SL_n`-structure on a rank-`n` holomorphic vector bundle `E`: a nowhere-vanishing
holomorphic volume form trivializing the determinant line bundle `⋀^n E`. -/
structure HolomorphicSLStructure (n : ℕ) {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (E : X → Type*) [TopologicalSpace (TotalSpace (Fin n → ℂ) E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x : X, TopologicalSpace (E x)]
    [FiberBundle (Fin n → ℂ) E] [VectorBundle ℂ (Fin n → ℂ) E] where
  vol : ∀ x : X, E x [⋀^Fin n]→ₗ[ℂ] ℂ
  vol_ne_zero : ∀ x : X, vol x ≠ 0
  vol_holo : ∀ (U : Opens X) (s : Fin n → HoloSection n E U),
    MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      (extendByZero (fun x : U => vol x.1 (fun k => (s k).toFun x))) U

/-- A holomorphic unramified double cover `p : X → Y` of Riemann surfaces together with its
canonical non-trivial deck involution `σ : X → X`. -/
structure IsHolomorphicDoubleCover {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
    (p : X → Y) (σ : X → X) : Prop where
  holo_proj : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) p
  holo_inv : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) σ
  isCovering : IsCoveringMap p
  fiber_card : ∀ y : Y, (p ⁻¹' {y}).ncard = 2
  involutive : Function.Involutive σ
  proj_comp_inv : ∀ x : X, p (σ x) = p x
  inv_ne : ∀ x : X, σ x ≠ x

/-- Preimage open `p⁻¹(U)` associated to an open subset `U` of `Y`. -/
def IsHolomorphicDoubleCover.preimageOpen {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {p : X → Y} {σ : X → X} (h : IsHolomorphicDoubleCover p σ) (U : Opens Y) : Opens X :=
  ⟨p ⁻¹' U, U.isOpen.preimage h.holo_proj.continuous⟩

/-- Pullback of `f ∈ 𝒪_Y(U)` to `(p_* 𝒪_X)(U) = 𝒪_X(p⁻¹(U))`. -/
def IsHolomorphicDoubleCover.projPull {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {p : X → Y} {σ : X → X} (h : IsHolomorphicDoubleCover p σ) {U : Opens Y}
    (f : HoloFun Y U) : HoloFun X (h.preimageOpen U) :=
  f.pullback h.holo_proj (fun _ hx => hx)

/-- Action of the canonical involution `σ` on `(p_* 𝒪_X)(U) = 𝒪_X(p⁻¹(U))`. -/
def IsHolomorphicDoubleCover.invPull {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {p : X → Y} {σ : X → X} (h : IsHolomorphicDoubleCover p σ) {U : Opens Y}
    (a : HoloFun X (h.preimageOpen U)) : HoloFun X (h.preimageOpen U) :=
  a.pullback h.holo_inv (fun x hx =>
    @Eq.subst Y (· ∈ (U : Set Y)) (p x) (p (σ x)) (h.proj_comp_inv x).symm hx)

/-- A `σ`-semilinear morphism of sheaves `(p_* E)|_U → (p_* 𝒪_X)|_U` over `(p_* 𝒪_X)|_U`. -/
structure SigmaSemilinearHom (n : ℕ) {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {p : X → Y} {σ : X → X} (h : IsHolomorphicDoubleCover p σ)
    (E : X → Type*) [TopologicalSpace (TotalSpace (Fin n → ℂ) E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x : X, TopologicalSpace (E x)]
    [FiberBundle (Fin n → ℂ) E] (U : Opens Y) where
  app : ∀ ⦃V : Opens Y⦄, V ≤ U →
    HoloSection n E (h.preimageOpen V) → HoloFun X (h.preimageOpen V)
  map_restrict : ∀ ⦃W V : Opens Y⦄ (hWV : W ≤ V) (hVU : V ≤ U)
    (w : HoloSection n E (h.preimageOpen V)),
    app (hWV.trans hVU) (w.restrict (@Set.preimage_mono X Y p W V hWV)) =
      @HoloFun.restrict X _ _ (h.preimageOpen W) (h.preimageOpen V)
        (@Set.preimage_mono X Y p W V hWV) (app hVU w)
  map_add : ∀ ⦃V : Opens Y⦄ (hVU : V ≤ U) (w₁ w₂ w : HoloSection n E (h.preimageOpen V)),
    HoloSection.IsAdd w₁ w₂ w → app hVU w = app hVU w₁ + app hVU w₂
  map_smul : ∀ ⦃V : Opens Y⦄ (hVU : V ≤ U) (a : HoloFun X (h.preimageOpen V))
    (w aw : HoloSection n E (h.preimageOpen V)),
    HoloSection.IsSMul a w aw → app hVU aw = h.invPull a * app hVU w

/-- An `𝒪_Y`-bilinear morphism of sheaves `ψ : p_* E × p_* E → p_* 𝒪_X` (linear over `p_* 𝒪_X` in
the first variable) satisfying `ψ(a v, w) = ψ(v, σ(a) w)` and `ψ(v, w) = σ(ψ(w, v))`. -/
structure PushforwardPairing (n : ℕ) {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {p : X → Y} {σ : X → X} (h : IsHolomorphicDoubleCover p σ)
    (E : X → Type*) [TopologicalSpace (TotalSpace (Fin n → ℂ) E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x : X, TopologicalSpace (E x)]
    [FiberBundle (Fin n → ℂ) E] where
  app : ∀ (U : Opens Y), HoloSection n E (h.preimageOpen U) →
    HoloSection n E (h.preimageOpen U) → HoloFun X (h.preimageOpen U)
  map_restrict : ∀ ⦃V U : Opens Y⦄ (hVU : V ≤ U)
    (v w : HoloSection n E (h.preimageOpen U)),
    app V (v.restrict (@Set.preimage_mono X Y p V U hVU))
      (w.restrict (@Set.preimage_mono X Y p V U hVU)) =
      @HoloFun.restrict X _ _ (h.preimageOpen V) (h.preimageOpen U)
        (@Set.preimage_mono X Y p V U hVU) (app U v w)
  add_left : ∀ (U : Opens Y) (v₁ v₂ v w : HoloSection n E (h.preimageOpen U)),
    HoloSection.IsAdd v₁ v₂ v → app U v w = app U v₁ w + app U v₂ w
  add_right : ∀ (U : Opens Y) (v w₁ w₂ w : HoloSection n E (h.preimageOpen U)),
    HoloSection.IsAdd w₁ w₂ w → app U v w = app U v w₁ + app U v w₂
  smul_base_left : ∀ (U : Opens Y) (f : HoloFun Y U)
    (v fv w : HoloSection n E (h.preimageOpen U)),
    HoloSection.IsSMul (h.projPull f) v fv → app U fv w = h.projPull f * app U v w
  smul_base_right : ∀ (U : Opens Y) (f : HoloFun Y U)
    (v w fw : HoloSection n E (h.preimageOpen U)),
    HoloSection.IsSMul (h.projPull f) w fw → app U v fw = h.projPull f * app U v w
  smul_left : ∀ (U : Opens Y) (a : HoloFun X (h.preimageOpen U))
    (v av w : HoloSection n E (h.preimageOpen U)),
    HoloSection.IsSMul a v av → app U av w = a * app U v w
  smul_right : ∀ (U : Opens Y) (a : HoloFun X (h.preimageOpen U))
    (v w aw : HoloSection n E (h.preimageOpen U)),
    HoloSection.IsSMul a w aw → app U v aw = h.invPull a * app U v w
  shift : ∀ (U : Opens Y) (a : HoloFun X (h.preimageOpen U))
    (v av w saw : HoloSection n E (h.preimageOpen U)),
    HoloSection.IsSMul a v av → HoloSection.IsSMul (h.invPull a) w saw →
    app U av w = app U v saw
  symm_inv : ∀ (U : Opens Y) (v w : HoloSection n E (h.preimageOpen U)),
    app U v w = h.invPull (app U w v)

/-- The adjoint sheaf morphism `v ↦ ψ(v, ·)` into `σ`-semilinear morphisms over `U`. -/
def PushforwardPairing.adjoint {n : ℕ} {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {p : X → Y} {σ : X → X} {h : IsHolomorphicDoubleCover p σ}
    {E : X → Type*} [TopologicalSpace (TotalSpace (Fin n → ℂ) E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x : X, TopologicalSpace (E x)]
    [FiberBundle (Fin n → ℂ) E] (ψ : PushforwardPairing n h E) (U : Opens Y)
    (v : HoloSection n E (h.preimageOpen U)) : SigmaSemilinearHom n h E U where
  app V hVU w := ψ.app V (v.restrict (@Set.preimage_mono X Y p V U hVU)) w
  map_restrict _ V hWV hVU w :=
    ψ.map_restrict hWV (v.restrict (@Set.preimage_mono X Y p V U hVU)) w
  map_add _ _ w₁ w₂ w hw := ψ.add_right _ _ w₁ w₂ w hw
  map_smul _ _ a w aw haw := ψ.smul_right _ a _ w aw haw

/-- A pushforward pairing `ψ` is perfect if its adjoint induces a sheaf isomorphism over every open
`U ⊆ Y`. -/
def PushforwardPairing.IsPerfect {n : ℕ} {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {p : X → Y} {σ : X → X} {h : IsHolomorphicDoubleCover p σ}
    {E : X → Type*} [TopologicalSpace (TotalSpace (Fin n → ℂ) E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x : X, TopologicalSpace (E x)]
    [FiberBundle (Fin n → ℂ) E] (ψ : PushforwardPairing n h E) : Prop :=
  ∀ U : Opens Y, Function.Bijective (ψ.adjoint U)

/-- An `𝒪_X`-linear morphism of sheaves `E|_U → 𝒪_X|_U`. -/
structure HoloDualSection (n : ℕ) {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (E : X → Type*) [TopologicalSpace (TotalSpace (Fin n → ℂ) E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x : X, TopologicalSpace (E x)]
    [FiberBundle (Fin n → ℂ) E] (U : Opens X) where
  app : ∀ ⦃V : Opens X⦄, V ≤ U → HoloSection n E V → HoloFun X V
  map_restrict : ∀ ⦃W V : Opens X⦄ (hWV : W ≤ V) (hVU : V ≤ U) (t : HoloSection n E V),
    app (hWV.trans hVU) (t.restrict hWV) = (app hVU t).restrict hWV
  map_add : ∀ ⦃V : Opens X⦄ (hVU : V ≤ U) (t₁ t₂ t : HoloSection n E V),
    HoloSection.IsAdd t₁ t₂ t → app hVU t = app hVU t₁ + app hVU t₂
  map_smul : ∀ ⦃V : Opens X⦄ (hVU : V ≤ U) (a : HoloFun X V) (t at' : HoloSection n E V),
    HoloSection.IsSMul a t at' → app hVU at' = a * app hVU t

/-- A holomorphic `𝒪_X`-bilinear sheaf pairing `β : E × E → 𝒪_X`. -/
structure HoloBilinearForm (n : ℕ) {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (E : X → Type*) [TopologicalSpace (TotalSpace (Fin n → ℂ) E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x : X, TopologicalSpace (E x)]
    [FiberBundle (Fin n → ℂ) E] where
  app : ∀ (U : Opens X), HoloSection n E U → HoloSection n E U → HoloFun X U
  map_restrict : ∀ ⦃V U : Opens X⦄ (hVU : V ≤ U) (s t : HoloSection n E U),
    app V (s.restrict hVU) (t.restrict hVU) = (app U s t).restrict hVU
  add_left : ∀ (U : Opens X) (s₁ s₂ s t : HoloSection n E U),
    HoloSection.IsAdd s₁ s₂ s → app U s t = app U s₁ t + app U s₂ t
  add_right : ∀ (U : Opens X) (s t₁ t₂ t : HoloSection n E U),
    HoloSection.IsAdd t₁ t₂ t → app U s t = app U s t₁ + app U s t₂
  smul_left : ∀ (U : Opens X) (a : HoloFun X U) (s as t : HoloSection n E U),
    HoloSection.IsSMul a s as → app U as t = a * app U s t
  smul_right : ∀ (U : Opens X) (a : HoloFun X U) (s t at' : HoloSection n E U),
    HoloSection.IsSMul a t at' → app U s at' = a * app U s t

/-- The adjoint sheaf morphism `s ↦ β(s, ·)` from `E` to `ℋom_{𝒪_X}(E, 𝒪_X)` over `U`. -/
def HoloBilinearForm.adjoint {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {E : X → Type*} [TopologicalSpace (TotalSpace (Fin n → ℂ) E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x : X, TopologicalSpace (E x)]
    [FiberBundle (Fin n → ℂ) E] (β : HoloBilinearForm n E) (U : Opens X)
    (s : HoloSection n E U) : HoloDualSection n E U where
  app _ hVU t := β.app _ (s.restrict hVU) t
  map_restrict _ _ hWV hVU t := β.map_restrict hWV (s.restrict hVU) t
  map_add _ _ t₁ t₂ t ht := β.add_right _ _ t₁ t₂ t ht
  map_smul _ _ a t at' hat := β.smul_right _ a _ t at' hat

/-- A holomorphic bilinear form `β` on `E` is perfect if its adjoint induces a sheaf isomorphism
`E ≃ ℋom_{𝒪_X}(E, 𝒪_X)`. -/
def HoloBilinearForm.IsPerfect {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {E : X → Type*} [TopologicalSpace (TotalSpace (Fin n → ℂ) E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x : X, TopologicalSpace (E x)]
    [FiberBundle (Fin n → ℂ) E] (β : HoloBilinearForm n E) : Prop :=
  ∀ U : Opens X, Function.Bijective (β.adjoint U)

/-- Does a holomorphic `SL_n`-bundle `E` on a double cover `p : X → Y` of Riemann surfaces with
canonical involution `σ` admit a perfect `𝒪_Y`-bilinear pairing `ψ : p_* E × p_* E → p_* 𝒪_X`
satisfying `ψ(a v, w) = ψ(v, σ(a) w)` and `ψ(v, w) = σ(ψ(w, v))` if and only if `E` admits a
perfect holomorphic bilinear form? -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (X Y : Type)
      [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [ConnectedSpace X] [CompactSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
      [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
      [ConnectedSpace Y] [CompactSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y]
      (p : X → Y) (σ : X → X) (h : IsHolomorphicDoubleCover p σ)
      (E : X → Type) [TopologicalSpace (TotalSpace (Fin n → ℂ) E)]
      [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x : X, TopologicalSpace (E x)]
      [FiberBundle (Fin n → ℂ) E] [VectorBundle ℂ (Fin n → ℂ) E]
      [ContMDiffVectorBundle ω (Fin n → ℂ) E 𝓘(ℂ, ℂ)],
      Nonempty (HolomorphicSLStructure n E) →
      ((∃ ψ : PushforwardPairing n h E, ψ.IsPerfect) ↔
        (∃ β : HoloBilinearForm n E, β.IsPerfect)) := by
  sorry

end OMA.S_mo_207544
