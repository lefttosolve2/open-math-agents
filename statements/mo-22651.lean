import Mathlib

open Manifold IsManifold Set Filter Topology ContinuousLinearMap
open scoped Manifold Topology ContDiff BigOperators

namespace OMA.S_mo_22651

/-- The complex model space `ℂⁿ × ℂ` of complex dimension `n + 1`, with the first `n` coordinates
tangential along a smooth divisor and the last coordinate normal to the divisor. -/
abbrev Model (n : ℕ) := (Fin n → ℂ) × ℂ

/-- A smooth compact complex divisor `D` (closed compact complex submanifold of complex
codimension `1`) inside a complex manifold `X` of complex dimension `n + 1`. -/
structure SmoothComplexDivisor (n : ℕ) (X : Type*)
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X] where
  carrier : Set X
  isClosed : IsClosed carrier
  isCompact : IsCompact carrier
  exists_adaptedChart :
    ∀ x ∈ carrier, ∃ e ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ X,
      x ∈ e.source ∧ ∀ q ∈ e.source, q ∈ carrier ↔ (e q).2 = 0

/-- A smooth compact complex divisor `D ⊂ X` together with the total space `N` of its holomorphic
normal bundle (with `D` identified with the zero section `D_N ⊂ N` via `zeroSec`), characterized
by compatible adapted holomorphic charts whose transitions on `N` are the normal linearizations of
the transitions on `X`. -/
structure NormalBundleDivisor (n : ℕ) (X N : Type*)
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    [TopologicalSpace N] [ChartedSpace (Model n) N] [IsManifold 𝓘(ℂ, Model n) ∞ N] where
  divX : SmoothComplexDivisor n X
  divN : SmoothComplexDivisor n N
  zeroSec : X → N
  zeroSecInv : N → X
  zeroSec_mapsTo : MapsTo zeroSec divX.carrier divN.carrier
  zeroSecInv_mapsTo : MapsTo zeroSecInv divN.carrier divX.carrier
  zeroSec_left_inv : ∀ x ∈ divX.carrier, zeroSecInv (zeroSec x) = x
  zeroSec_right_inv : ∀ y ∈ divN.carrier, zeroSec (zeroSecInv y) = y
  continuousOn_zeroSec : ContinuousOn zeroSec divX.carrier
  continuousOn_zeroSecInv : ContinuousOn zeroSecInv divN.carrier
  normalAtlas : Set (OpenPartialHomeomorph X (Model n) × OpenPartialHomeomorph N (Model n))
  normalAtlas_mem :
    ∀ pair ∈ normalAtlas,
      pair.1 ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ X ∧
      pair.2 ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ N ∧
      (∀ q ∈ pair.1.source, q ∈ divX.carrier ↔ (pair.1 q).2 = 0) ∧
      (∀ r ∈ pair.2.source, r ∈ divN.carrier ↔ (pair.2 r).2 = 0) ∧
      (∀ q ∈ pair.1.source ∩ divX.carrier,
        zeroSec q ∈ pair.2.source ∧ pair.2 (zeroSec q) = pair.1 q) ∧
      (∀ r ∈ pair.2.source ∩ divN.carrier,
        zeroSecInv r ∈ pair.1.source ∧ pair.1 (zeroSecInv r) = pair.2 r)
  normalAtlas_covers :
    ∀ x ∈ divX.carrier, ∃ pair ∈ normalAtlas, x ∈ pair.1.source ∧ zeroSec x ∈ pair.2.source
  normal_linear_transition :
    ∀ pair₁ ∈ normalAtlas, ∀ pair₂ ∈ normalAtlas,
      ∀ x ∈ pair₁.1.source ∩ pair₂.1.source ∩ divX.carrier,
        let w := (pair₁.1 x).1
        ∀ ζ : ℂ, (w, ζ) ∈ pair₁.2.target → pair₁.2.symm (w, ζ) ∈ pair₂.2.source →
          (pair₂.2 (pair₁.2.symm (w, ζ))).1 = (pair₂.1 (pair₁.1.symm (w, 0))).1 ∧
          (pair₂.2 (pair₁.2.symm (w, ζ))).2 =
            deriv (fun z : ℂ => (pair₂.1 (pair₁.1.symm (w, z))).2) 0 * ζ

/-- A Kähler structure on a complex manifold `X`: a smooth positive-definite Hermitian metric on
the holomorphic tangent bundle whose fundamental `(1, 1)`-form `α(u, v) = -Im(h(u, v))` is closed
(`dα = 0`) in every holomorphic chart. -/
structure KahlerStructure (n : ℕ) (X : Type*)
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X] where
  metric : ∀ x : X, TangentSpace 𝓘(ℂ, Model n) x → TangentSpace 𝓘(ℂ, Model n) x → ℂ
  linear_left : ∀ (x : X) (a b : ℂ) (u₁ u₂ v : TangentSpace 𝓘(ℂ, Model n) x),
    metric x (a • u₁ + b • u₂) v = a * metric x u₁ v + b * metric x u₂ v
  conj_symm : ∀ (x : X) (u v : TangentSpace 𝓘(ℂ, Model n) x),
    metric x v u = star (metric x u v)
  pos_def : ∀ (x : X) (u : TangentSpace 𝓘(ℂ, Model n) x),
    u ≠ 0 → 0 < (metric x u u).re
  smooth_in_charts :
    ∀ e ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ X, ∀ u v : Model n,
      ContDiffOn ℝ ∞
        (fun y : Model n =>
          metric (e.symm y)
            (mfderiv 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) e.symm y u)
            (mfderiv 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) e.symm y v))
        e.target
  closed_kahlerForm :
    ∀ e ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ X, ∀ y ∈ e.target, ∀ u v w : Model n,
      let α : Model n → Model n → Model n → ℝ := fun z a b =>
        -(metric (e.symm z)
            (mfderiv 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) e.symm z a)
            (mfderiv 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) e.symm z b)).im
      fderiv ℝ (fun z => α z v w) y u - fderiv ℝ (fun z => α z u w) y v +
        fderiv ℝ (fun z => α z u v) y w = 0

/-- A function `f : X → ℂ` is holomorphic on an open set `U ⊆ X`. -/
def IsHolOn (n : ℕ) {X : Type*} [TopologicalSpace X] [ChartedSpace (Model n) X]
    (U : Set X) (f : X → ℂ) : Prop :=
  ContMDiffOn 𝓘(ℂ, Model n) 𝓘(ℂ, ℂ) ∞ f U

/-- A function `f : X → ℂ` is holomorphic on an open neighbourhood of `U ∩ D` inside `U`
(representing a section of the pulled-back holomorphic sheaf `i⁻¹ O_X` over `U ∩ D`). -/
def IsHolNearD {n : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    (D : SmoothComplexDivisor n X) (U : Set X) (f : X → ℂ) : Prop :=
  ∃ U' ⊆ U, IsOpen U' ∧ U ∩ D.carrier ⊆ U' ∧ IsHolOn n U' f

/-- A holomorphic function `f` on `U` lies in `m^k(U)` (vanishes to order at least `k` along
`D ∩ U`): in every holomorphic chart at every `x ∈ U ∩ D`, all complex Fréchet derivatives of
order `< k` vanish. -/
def VanishesToOrder {n : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    (D : SmoothComplexDivisor n X) (k : ℕ) (U : Set X) (f : X → ℂ) : Prop :=
  ∀ x ∈ U ∩ D.carrier, ∀ e ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ X, x ∈ e.source →
    ∀ j < k, iteratedFDeriv ℂ j (f ∘ e.symm) (e x) = 0

/-- Congruence of holomorphic functions on `U` modulo `m^k(U)`. -/
def EqModOrder {n : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    (D : SmoothComplexDivisor n X) (k : ℕ) (U : Set X) (f g : X → ℂ) : Prop :=
  VanishesToOrder D k U (fun x => f x - g x)

/-- Open neighbourhoods `U ⊆ X` and `V ⊆ N` are compatible along `D` if they cut out the same
open subset of `D` under the zero-section identification `zeroSec : D ≃ D_N`. -/
def CompatOpens {n : ℕ} {X N : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    [TopologicalSpace N] [ChartedSpace (Model n) N] [IsManifold 𝓘(ℂ, Model n) ∞ N]
    (P : NormalBundleDivisor n X N) (U : Set X) (V : Set N) : Prop :=
  IsOpen U ∧ IsOpen V ∧ P.zeroSec '' (U ∩ P.divX.carrier) = V ∩ P.divN.carrier

/-- An isomorphism `ψ_k : (D, O_X / m^k) → (D, O_N / p^k)` between the `k`-th infinitesimal
neighbourhoods of `D ⊂ X` and `D ⊂ N`, fixing `D` pointwise (sheaf isomorphism of `ℂ`-algebras
`O_N / p^k ≃ O_X / m^k` over `id_D`, presented on holomorphic germ representatives along `D`
modulo `m^k` and `p^k`). -/
structure InfNbhdIso {n : ℕ} {X N : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    [TopologicalSpace N] [ChartedSpace (Model n) N] [IsManifold 𝓘(ℂ, Model n) ∞ N]
    (P : NormalBundleDivisor n X N) (k : ℕ) where
  pull : Set X → Set N → (N → ℂ) → (X → ℂ)
  push : Set X → Set N → (X → ℂ) → (N → ℂ)
  pull_hol : ∀ U V h, CompatOpens P U V → IsHolNearD P.divN V h →
    IsHolNearD P.divX U (pull U V h)
  push_hol : ∀ U V f, CompatOpens P U V → IsHolNearD P.divX U f →
    IsHolNearD P.divN V (push U V f)
  pull_congr : ∀ U V h₁ h₂, CompatOpens P U V →
    IsHolNearD P.divN V h₁ → IsHolNearD P.divN V h₂ →
    EqModOrder P.divN k V h₁ h₂ → EqModOrder P.divX k U (pull U V h₁) (pull U V h₂)
  push_congr : ∀ U V f₁ f₂, CompatOpens P U V →
    IsHolNearD P.divX U f₁ → IsHolNearD P.divX U f₂ →
    EqModOrder P.divX k U f₁ f₂ → EqModOrder P.divN k V (push U V f₁) (push U V f₂)
  pull_const : ∀ U V (c : ℂ), CompatOpens P U V →
    EqModOrder P.divX k U (pull U V (fun _ => c)) (fun _ => c)
  pull_add : ∀ U V h₁ h₂, CompatOpens P U V →
    IsHolNearD P.divN V h₁ → IsHolNearD P.divN V h₂ →
    EqModOrder P.divX k U (pull U V (fun y => h₁ y + h₂ y))
      (fun x => pull U V h₁ x + pull U V h₂ x)
  pull_mul : ∀ U V h₁ h₂, CompatOpens P U V →
    IsHolNearD P.divN V h₁ → IsHolNearD P.divN V h₂ →
    EqModOrder P.divX k U (pull U V (fun y => h₁ y * h₂ y))
      (fun x => pull U V h₁ x * pull U V h₂ x)
  push_const : ∀ U V (c : ℂ), CompatOpens P U V →
    EqModOrder P.divN k V (push U V (fun _ => c)) (fun _ => c)
  push_add : ∀ U V f₁ f₂, CompatOpens P U V →
    IsHolNearD P.divX U f₁ → IsHolNearD P.divX U f₂ →
    EqModOrder P.divN k V (push U V (fun x => f₁ x + f₂ x))
      (fun y => push U V f₁ y + push U V f₂ y)
  push_mul : ∀ U V f₁ f₂, CompatOpens P U V →
    IsHolNearD P.divX U f₁ → IsHolNearD P.divX U f₂ →
    EqModOrder P.divN k V (push U V (fun x => f₁ x * f₂ x))
      (fun y => push U V f₁ y * push U V f₂ y)
  pull_restrict : ∀ U U' V V' h, CompatOpens P U V → CompatOpens P U' V' →
    U' ⊆ U → V' ⊆ V → IsHolNearD P.divN V h →
    EqModOrder P.divX k U' (pull U' V' h) (pull U V h)
  push_restrict : ∀ U U' V V' f, CompatOpens P U V → CompatOpens P U' V' →
    U' ⊆ U → V' ⊆ V → IsHolNearD P.divX U f →
    EqModOrder P.divN k V' (push U' V' f) (push U V f)
  pull_fixes_D : ∀ U V h, CompatOpens P U V → IsHolNearD P.divN V h →
    ∀ x ∈ U ∩ P.divX.carrier, pull U V h x = h (P.zeroSec x)
  push_fixes_D : ∀ U V f, CompatOpens P U V → IsHolNearD P.divX U f →
    ∀ y ∈ V ∩ P.divN.carrier, push U V f y = f (P.zeroSecInv y)
  pull_push : ∀ U V f, CompatOpens P U V → IsHolNearD P.divX U f →
    EqModOrder P.divX k U (pull U V (push U V f)) f
  push_pull : ∀ U V h, CompatOpens P U V → IsHolNearD P.divN V h →
    EqModOrder P.divN k V (push U V (pull U V h)) h

/-- Equality of two infinitesimal neighbourhood isomorphisms as sheaf morphisms `O_N / p^k ≃
O_X / m^k`. -/
def InfNbhdIso.Equiv {n : ℕ} {X N : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    [TopologicalSpace N] [ChartedSpace (Model n) N] [IsManifold 𝓘(ℂ, Model n) ∞ N]
    {P : NormalBundleDivisor n X N} {k : ℕ} (ψ₁ ψ₂ : InfNbhdIso P k) : Prop :=
  ∀ U V h, CompatOpens P U V → IsHolNearD P.divN V h →
    EqModOrder P.divX k U (ψ₁.pull U V h) (ψ₂.pull U V h)

/-- A global `C^∞` diffeomorphism fixing `D` pointwise between an open tubular neighbourhood of
`D` in `X` and an open tubular neighbourhood of `D_N` in `N`. -/
structure TubularDiffeo {n : ℕ} {X N : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    [TopologicalSpace N] [ChartedSpace (Model n) N] [IsManifold 𝓘(ℂ, Model n) ∞ N]
    (P : NormalBundleDivisor n X N) where
  source : Set X
  target : Set N
  isOpen_source : IsOpen source
  isOpen_target : IsOpen target
  divX_subset : P.divX.carrier ⊆ source
  divN_subset : P.divN.carrier ⊆ target
  toFun : X → N
  invFun : N → X
  mapsTo : MapsTo toFun source target
  invMapsTo : MapsTo invFun target source
  left_inv : ∀ x ∈ source, invFun (toFun x) = x
  right_inv : ∀ y ∈ target, toFun (invFun y) = y
  contMDiffOn_toFun : ContMDiffOn 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ toFun source
  contMDiffOn_invFun : ContMDiffOn 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ invFun target
  fixes_D : ∀ x ∈ P.divX.carrier, toFun x = P.zeroSec x

/-- Two `C^∞` tubular-neighbourhood diffeomorphisms have the same real `C^∞` `k`-jet along `D` if
all real Fréchet derivatives of order `≤ k` agree at every `x ∈ D` in every holomorphic chart
pair. -/
def SameSmoothJetAlongD {n : ℕ} {X N : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    [TopologicalSpace N] [ChartedSpace (Model n) N] [IsManifold 𝓘(ℂ, Model n) ∞ N]
    (P : NormalBundleDivisor n X N) (k : ℕ) (F G : TubularDiffeo P) : Prop :=
  ∀ x ∈ P.divX.carrier,
    ∀ eX ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ X, x ∈ eX.source →
    ∀ eN ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ N, P.zeroSec x ∈ eN.source →
      ∀ j ≤ k,
        iteratedFDeriv ℝ j (eN ∘ F.toFun ∘ eX.symm) (eX x) =
          iteratedFDeriv ℝ j (eN ∘ G.toFun ∘ eX.symm) (eX x)

/-- A `C^∞` tubular-neighbourhood diffeomorphism `F` realizes an isomorphism
`ψ : (D, O_X / m^{k+1}) → (D, O_N / p^{k+1})` to order `k` along `D` if near every `x ∈ D` there
is a local holomorphic map `H` fixing `D` that locally induces `ψ` modulo `m^{k+1}` and agrees
with `F` in all real `C^∞` derivatives of order `≤ k` at `x`. -/
def RealizesInfIso {n : ℕ} {X N : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    [TopologicalSpace N] [ChartedSpace (Model n) N] [IsManifold 𝓘(ℂ, Model n) ∞ N]
    (P : NormalBundleDivisor n X N) (k : ℕ)
    (F : TubularDiffeo P) (ψ : InfNbhdIso P (k + 1)) : Prop :=
  ∀ x ∈ P.divX.carrier,
    ∃ (Ux : Set X) (Vx : Set N) (H : X → N),
      CompatOpens P Ux Vx ∧ x ∈ Ux ∧ MapsTo H Ux Vx ∧
      ContMDiffOn 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ H Ux ∧
      (∀ q ∈ Ux ∩ P.divX.carrier, H q = P.zeroSec q) ∧
      (∀ U' V' h, CompatOpens P U' V' → U' ⊆ Ux → V' ⊆ Vx → MapsTo H U' V' →
        IsHolNearD P.divN V' h → EqModOrder P.divX (k + 1) U' (ψ.pull U' V' h) (h ∘ H)) ∧
      (∀ eX ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ X, x ∈ eX.source →
        ∀ eN ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ N, P.zeroSec x ∈ eN.source →
          ∀ j ≤ k,
            iteratedFDeriv ℝ j (eN ∘ F.toFun ∘ eX.symm) (eX x) =
              iteratedFDeriv ℝ j (eN ∘ H ∘ eX.symm) (eX x))

/-- A holomorphic automorphism of an open tubular neighbourhood of `D_N` in `N`, fixing `D_N`
pointwise. -/
structure TubularBiholoAuto {n : ℕ} {X N : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    [TopologicalSpace N] [ChartedSpace (Model n) N] [IsManifold 𝓘(ℂ, Model n) ∞ N]
    (P : NormalBundleDivisor n X N) where
  source : Set N
  target : Set N
  isOpen_source : IsOpen source
  isOpen_target : IsOpen target
  divN_subset_source : P.divN.carrier ⊆ source
  divN_subset_target : P.divN.carrier ⊆ target
  toFun : N → N
  invFun : N → N
  mapsTo : MapsTo toFun source target
  invMapsTo : MapsTo invFun target source
  left_inv : ∀ y ∈ source, invFun (toFun y) = y
  right_inv : ∀ y ∈ target, toFun (invFun y) = y
  contMDiffOn_toFun : ContMDiffOn 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ toFun source
  contMDiffOn_invFun : ContMDiffOn 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ invFun target
  fixes_DN : ∀ y ∈ P.divN.carrier, toFun y = y

/-- A tubular diffeomorphism `F` induces an infinitesimal neighbourhood isomorphism `ψ` of order
`l` if `F` is holomorphic on its domain and `ψ.pull` agrees with pullback `h ↦ h ∘ F` modulo
`m^l`. -/
def InducesInfIso {n : ℕ} {X N : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    [TopologicalSpace N] [ChartedSpace (Model n) N] [IsManifold 𝓘(ℂ, Model n) ∞ N]
    (P : NormalBundleDivisor n X N) (l : ℕ) (F : TubularDiffeo P) (ψ : InfNbhdIso P l) : Prop :=
  ContMDiffOn 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ F.toFun F.source ∧
  ContMDiffOn 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ F.invFun F.target ∧
  ∀ U V h, CompatOpens P U V → U ⊆ F.source → V ⊆ F.target → MapsTo F.toFun U V →
    IsHolNearD P.divN V h → EqModOrder P.divX l U (ψ.pull U V h) (h ∘ F.toFun)

/-- Post-composition of `ψ : InfNbhdIso P l` by a holomorphic tubular automorphism `γ` of `N`
fixing `D_N` (given as a relation `IsPostComp P l γ ψ ψ'`). -/
def IsPostCompInfIso {n : ℕ} {X N : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    [TopologicalSpace N] [ChartedSpace (Model n) N] [IsManifold 𝓘(ℂ, Model n) ∞ N]
    (P : NormalBundleDivisor n X N) (l : ℕ)
    (γ : TubularBiholoAuto P) (ψ ψ' : InfNbhdIso P l) : Prop :=
  ∀ U V h, CompatOpens P U V → V ⊆ γ.target → IsHolNearD P.divN V h →
    EqModOrder P.divX l U (ψ'.pull U V h)
      (ψ.pull U (γ.source ∩ γ.toFun ⁻¹' V) (h ∘ γ.toFun))

/-- Post-composition of a `C^∞` tubular diffeomorphism `F` by a holomorphic tubular automorphism
`γ` of `N` fixing `D_N` (expressed as a relation `IsPostCompDiffeo P γ F F'`). -/
def IsPostCompDiffeo {n : ℕ} {X N : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    [TopologicalSpace N] [ChartedSpace (Model n) N] [IsManifold 𝓘(ℂ, Model n) ∞ N]
    (P : NormalBundleDivisor n X N)
    (γ : TubularBiholoAuto P) (F F' : TubularDiffeo P) : Prop :=
  ∃ U ⊆ F.source ∩ F'.source, IsOpen U ∧ P.divX.carrier ⊆ U ∧
    MapsTo F.toFun U γ.source ∧ ∀ x ∈ U, F'.toFun x = γ.toFun (F.toFun x)

/-- MO 22651 ('Does an isomorphism between infinitesimal neighbourhoods induce a jet of a
diffeomorphism?'):
1. (Sharp positive theorem) For any smooth compact complex divisor `D` in a complex manifold
   `X` (`T2`, `SigmaCompact`) with normal bundle `N` and any `k ≥ 1`, every `(k+1)`-st order
   infinitesimal neighbourhood isomorphism `ψ : (D, O_X / m^{k+1}) ≃ (D, O_N / p^{k+1})` is
   realized by a global `C^∞` tubular diffeomorphism `F`, determines the real `C^∞` `k`-jet
   of `F` along `D` uniquely and equivariantly under holomorphic tubular automorphisms of `N`,
   and is uniquely recovered from that `k`-jet.
2. (Sharpness / non-uniqueness & non-naturality at order `l` from `l`-th neighbourhood) On an
   explicit compact Kähler manifold `X` with nonempty smooth divisor `D`, for every `l ≥ 1`,
   there exist holomorphic tubular diffeomorphisms inducing the same `l`-th infinitesimal
   neighbourhood isomorphism with distinct real `l`-jets along `D`, and no equivariant
   assignment from `l`-th infinitesimal isomorphisms to real `l`-jets exists.
3. (Obstruction to surjectivity onto all `C^∞` `k`-jets) On the same compact Kähler example,
   for every `k ≥ 1`, there exists a global `C^∞` tubular diffeomorphism whose `k`-jet along
   `D` is not realized by any `(k+1)`-st infinitesimal neighbourhood isomorphism. -/
theorem main :
    -- Part 1 (Sharp positive theorem at order `k` from `(k+1)`-st infinitesimal neighbourhood):
    (∀ (n : ℕ) (X N : Type) [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X]
        [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
        [TopologicalSpace N] [T2Space N]
        [ChartedSpace (Model n) N] [IsManifold 𝓘(ℂ, Model n) ∞ N]
        (P : NormalBundleDivisor n X N) (k : ℕ), 1 ≤ k →
        ∀ ψ : InfNbhdIso P (k + 1),
          (∃ F : TubularDiffeo P, RealizesInfIso P k F ψ) ∧
          (∀ F₁ F₂ : TubularDiffeo P,
            RealizesInfIso P k F₁ ψ → RealizesInfIso P k F₂ ψ →
            SameSmoothJetAlongD P k F₁ F₂) ∧
          (∀ (γ : TubularBiholoAuto P) (ψ' : InfNbhdIso P (k + 1)) (F F' : TubularDiffeo P),
            RealizesInfIso P k F ψ → IsPostCompInfIso P (k + 1) γ ψ ψ' →
            IsPostCompDiffeo P γ F F' → RealizesInfIso P k F' ψ') ∧
          (∀ (ψ₂ : InfNbhdIso P (k + 1)) (F₁ F₂ : TubularDiffeo P),
            RealizesInfIso P k F₁ ψ → RealizesInfIso P k F₂ ψ₂ →
            SameSmoothJetAlongD P k F₁ F₂ → InfNbhdIso.Equiv ψ ψ₂)) ∧
    -- Parts 2 & 3 (Explicit compact Kähler counterexample `X = ℂP¹ × ℂP¹`, `D = ℂP¹ × {0}`):
    (∃ (X N : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
        (_ : ChartedSpace (Model 1) X) (_ : IsManifold 𝓘(ℂ, Model 1) ∞ X)
        (_ : TopologicalSpace N) (_ : T2Space N)
        (_ : ChartedSpace (Model 1) N) (_ : IsManifold 𝓘(ℂ, Model 1) ∞ N)
        (_ : KahlerStructure 1 X) (P : NormalBundleDivisor 1 X N),
        P.divX.carrier.Nonempty ∧
        (∀ l : ℕ, 1 ≤ l →
          ∃ (ψ : InfNbhdIso P l) (F₁ F₂ : TubularDiffeo P),
            InducesInfIso P l F₁ ψ ∧ InducesInfIso P l F₂ ψ ∧
            ¬ SameSmoothJetAlongD P l F₁ F₂) ∧
        (∀ l : ℕ, 1 ≤ l →
          ¬ ∃ s : InfNbhdIso P l → TubularDiffeo P,
            ∀ (γ : TubularBiholoAuto P) (ψ ψ' : InfNbhdIso P l) (F' : TubularDiffeo P),
              IsPostCompInfIso P l γ ψ ψ' →
              IsPostCompDiffeo P γ (s ψ) F' →
              SameSmoothJetAlongD P l (s ψ') F') ∧
        (∀ k : ℕ, 1 ≤ k →
          ∃ G : TubularDiffeo P,
            ∀ ψ : InfNbhdIso P (k + 1), ¬ RealizesInfIso P k G ψ)) := by
  sorry

end OMA.S_mo_22651
