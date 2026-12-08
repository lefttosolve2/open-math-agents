import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Taylor expansion on convenient manifolds

Source: https://mathoverflow.net/questions/497900

Following Kriegl and Michor, *The Convenient Setting of Global Analysis* (AMS Mathematical
Surveys and Monographs 53, 1997), subsections 1.2, 2.2, 2.12, 2.14, 3.11, 3.18, 27.1--27.4,
28.12--28.15, 29.9, and 37.26--37.28, we formalize convenient vector spaces, convenient
smooth manifolds, their kinematic tangent bundles, linear connections and covariant
derivatives, the covariant Hessian of a smooth scalar function, and the second-order covariant
Taylor expansion of a smooth function `ϕ : M → ℝ` along a smooth curve `f : [0, 1] → M`
around `p = f(0)`.
-/

namespace OMA.S_mo_497900

universe u v w u' v' w'

/-- A curve `c : ℝ → E` into a topological vector space has derivative `v` at `t` if the
difference quotients `s⁻¹ • (c (t + s) - c t)` converge to `v` as `s → 0`, `s ≠ 0`
(Kriegl--Michor 1997, 1.2). -/
def HasCurveDerivAt {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (c : ℝ → E) (v : E) (t : ℝ) : Prop :=
  Filter.Tendsto (fun s : ℝ => s⁻¹ • (c (t + s) - c t))
    (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds v)

/-- Inductive specification that `d : ℝ → E` is the `n`-th iterated derivative of `c : ℝ → E`
(Kriegl--Michor 1997, 1.2). -/
inductive HasIterCurveDeriv {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] :
    ℕ → (ℝ → E) → (ℝ → E) → Prop
  | zero (c : ℝ → E) : HasIterCurveDeriv 0 c c
  | succ {n : ℕ} {c d d' : ℝ → E} :
      HasIterCurveDeriv n c d →
      (∀ t : ℝ, HasCurveDerivAt d (d' t) t) →
      HasIterCurveDeriv (n + 1) c d'

/-- A curve `c : ℝ → E` is smooth (`C^∞`) if all its iterated derivatives exist
(Kriegl--Michor 1997, 1.2). -/
def IsCSmoothCurve {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (c : ℝ → E) : Prop :=
  ∀ n : ℕ, ∃ d : ℝ → E, HasIterCurveDeriv n c d

/-- A sequence `x : ℕ → E` is Mackey--Cauchy if there exists a von Neumann bounded set `B ⊆ E`
such that `x m - x n ∈ ε • B` eventually for every `ε > 0` (Kriegl--Michor 1997, 2.2). -/
def IsMackeyCauchy {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (x : ℕ → E) : Prop :=
  ∃ B : Set E, Bornology.IsVonNBounded ℝ B ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, x m - x n ∈ Set.image (fun b => ε • b) B

/-- A Hausdorff locally convex space `E` is `c^∞`-complete (convenient) if every
Mackey--Cauchy sequence converges in `E` (Kriegl--Michor 1997, 2.2 and Theorem 2.14, p. 20). -/
def IsConvenientSpace (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] : Prop :=
  ∀ x : ℕ → E, IsMackeyCauchy x → ∃ a : E, Filter.Tendsto x Filter.atTop (nhds a)

/-- A subset `U ⊆ E` is `c^∞`-open if it is open in the final topology with respect to all
smooth curves `ℝ → E` (Kriegl--Michor 1997, 2.12). -/
def IsCInftyOpen {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (U : Set E) : Prop :=
  ∀ c : ℝ → E, IsCSmoothCurve c → IsOpen (c ⁻¹' U)

/-- A mapping `f : E → F` is smooth on a `c^∞`-open subset `U ⊆ E` if it maps every smooth
curve with image in `U` to a smooth curve in `F` (Kriegl--Michor 1997, 3.11). -/
def IsCSmoothMap {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (U : Set E) (f : E → F) : Prop :=
  ∀ c : ℝ → E, IsCSmoothCurve c → Set.range c ⊆ U → IsCSmoothCurve (f ∘ c)

/-- The directional derivative `df(x)v := lim_{t → 0} t⁻¹ • (f(x + t • v) - f(x))`
(Kriegl--Michor 1997, Theorem 3.18). -/
noncomputable def cDeriv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (f : E → F) (x v : E) : F :=
  Filter.limUnder (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (fun t : ℝ => t⁻¹ • (f (x + t • v) - f x))

/-- A bundled real Hausdorff convenient (`c^∞`-complete) locally convex vector space
(Kriegl--Michor 1997, Theorem 2.14, p. 20). -/
structure ConvenientSpace : Type (u + 1) where
  Carrier : Type u
  [addCommGroup : AddCommGroup Carrier]
  [module : Module ℝ Carrier]
  [topologicalSpace : TopologicalSpace Carrier]
  [isTopologicalAddGroup : IsTopologicalAddGroup Carrier]
  [continuousSMul : ContinuousSMul ℝ Carrier]
  [locallyConvexSpace : LocallyConvexSpace ℝ Carrier]
  [t2Space : T2Space Carrier]
  convenient : IsConvenientSpace Carrier

instance instCSAddCommGroup (E : ConvenientSpace.{u}) : AddCommGroup E.Carrier :=
  E.addCommGroup

instance instCSModule (E : ConvenientSpace.{u}) : Module ℝ E.Carrier :=
  E.module

instance instCSTopSpace (E : ConvenientSpace.{u}) : TopologicalSpace E.Carrier :=
  E.topologicalSpace

instance instCSTopAddGroup (E : ConvenientSpace.{u}) : IsTopologicalAddGroup E.Carrier :=
  E.isTopologicalAddGroup

instance instCSContSMul (E : ConvenientSpace.{u}) : ContinuousSMul ℝ E.Carrier :=
  E.continuousSMul

instance instCSLocallyConvex (E : ConvenientSpace.{u}) : LocallyConvexSpace ℝ E.Carrier :=
  E.locallyConvexSpace

instance instCST2 (E : ConvenientSpace.{u}) : T2Space E.Carrier :=
  E.t2Space

/-- A chart `(U, u)` on a set `X` onto a `c^∞`-open subset of a convenient vector space
(Kriegl--Michor 1997, 27.1, p. 264). -/
structure ConvenientChart (X : Type v) : Type (max (u + 1) v) where
  dom : Set X
  model : ConvenientSpace.{u}
  target : Set model.Carrier
  target_open : IsCInftyOpen target
  toFun : X → model.Carrier
  invFun : model.Carrier → X
  mapsTo : Set.MapsTo toFun dom target
  inv_mapsTo : Set.MapsTo invFun target dom
  left_inv : ∀ ⦃x : X⦄, x ∈ dom → invFun (toFun x) = x
  right_inv : ∀ ⦃z : model.Carrier⦄, z ∈ target → toFun (invFun z) = z

/-- Smooth compatibility of two charts on `X`: overlap images are `c^∞`-open and both chart
changings are smooth (Kriegl--Michor 1997, 27.1, p. 264). -/
def ChartsCompatible {X : Type v} (c₁ c₂ : ConvenientChart.{u, v} X) : Prop :=
  IsCInftyOpen (c₁.toFun '' (c₁.dom ∩ c₂.dom)) ∧
  IsCInftyOpen (c₂.toFun '' (c₁.dom ∩ c₂.dom)) ∧
  IsCSmoothMap (c₁.toFun '' (c₁.dom ∩ c₂.dom)) (c₂.toFun ∘ c₁.invFun) ∧
  IsCSmoothMap (c₂.toFun '' (c₁.dom ∩ c₂.dom)) (c₁.toFun ∘ c₂.invFun)

/-- A smooth (`C^∞`) convenient manifold structure on a carrier type `X` with atlas indexed by
`A`: a smoothly compatible covering family of charts into convenient vector spaces that is
smoothly Hausdorff (Kriegl--Michor 1997, 27.1--27.4, pp. 264--265). -/
structure ConvenientManifold (X : Type v) (A : Type w) : Type (max (u + 1) v w) where
  chart : A → ConvenientChart.{u, v} X
  cover : ∀ x : X, ∃ α : A, x ∈ (chart α).dom
  compat : ∀ α β : A, ChartsCompatible (chart α) (chart β)
  smoothlyHausdorff : ∀ ⦃x y : X⦄, x ≠ y →
    ∃ ϕ : X → ℝ,
      (∀ α : A, IsCSmoothMap (chart α).target (ϕ ∘ (chart α).invFun)) ∧ ϕ x ≠ ϕ y

/-- A subset `W ⊆ X` is open in the natural manifold topology if its image in every chart is
`c^∞`-open (Kriegl--Michor 1997, 27.4). -/
def IsManifoldOpen {X : Type v} {A : Type w} (M : ConvenientManifold.{u, v, w} X A)
    (W : Set X) : Prop :=
  ∀ α : A, IsCInftyOpen ((M.chart α).toFun '' (W ∩ (M.chart α).dom))

/-- A scalar function `ϕ : X → ℝ` is smooth (`ϕ ∈ C^∞(M, ℝ)`) if `ϕ ∘ u_α⁻¹` is smooth on
every chart target (Kriegl--Michor 1997, 27.2). -/
def IsSmoothScalar {X : Type v} {A : Type w} (M : ConvenientManifold.{u, v, w} X A)
    (ϕ : X → ℝ) : Prop :=
  ∀ α : A, IsCSmoothMap (M.chart α).target (ϕ ∘ (M.chart α).invFun)

/-- A mapping `g : X → Y` between convenient manifolds is smooth if around every `x ∈ X` and
chart `β` containing `g(x)`, `u_β ∘ g ∘ u_α⁻¹` is smooth on a `c^∞`-open neighborhood in some
chart `α` around `x` (Kriegl--Michor 1997, 27.2, p. 264). -/
def IsManifoldSmooth {X : Type v} {A : Type w} {Y : Type v'} {B : Type w'}
    (M : ConvenientManifold.{u, v, w} X A) (N : ConvenientManifold.{u', v', w'} Y B)
    (g : X → Y) : Prop :=
  ∀ (x : X) (β : B), g x ∈ (N.chart β).dom →
    ∃ (α : A) (W : Set X),
      x ∈ W ∧ W ⊆ (M.chart α).dom ∧ Set.MapsTo g W (N.chart β).dom ∧
      IsCInftyOpen ((M.chart α).toFun '' W) ∧
      IsCSmoothMap ((M.chart α).toFun '' W)
        ((N.chart β).toFun ∘ g ∘ (M.chart α).invFun)

/-- Chart representatives `(x, v, α)` of kinematic tangent vectors of `M`
(Kriegl--Michor 1997, 28.12). -/
structure TangentRep {X : Type v} {A : Type w}
    (M : ConvenientManifold.{u, v, w} X A) : Type (max u v w) where
  chartIdx : A
  base : X
  base_mem : base ∈ (M.chart chartIdx).dom
  vec : (M.chart chartIdx).model.Carrier

/-- Chart transition identification `(x, v, α) ∼ (y, w, β)` defining the kinematic tangent
bundle `TM` (Kriegl--Michor 1997, 28.12, p. 284). -/
def TangentRel {X : Type v} {A : Type w} (M : ConvenientManifold.{u, v, w} X A)
    (a b : TangentRep M) : Prop :=
  a.base = b.base ∧
  a.vec = cDeriv ((M.chart a.chartIdx).toFun ∘ (M.chart b.chartIdx).invFun)
    ((M.chart b.chartIdx).toFun b.base) b.vec

/-- The kinematic tangent bundle `TM` of a convenient manifold `M`
(Kriegl--Michor 1997, 28.12). -/
def TangentBundle {X : Type v} {A : Type w}
    (M : ConvenientManifold.{u, v, w} X A) : Type (max u v w) :=
  Quot (TangentRel M)

/-- Footpoint projection `π_M : TM → M` (Kriegl--Michor 1997, 28.12). -/
def tangentProj {X : Type v} {A : Type w} (M : ConvenientManifold.{u, v, w} X A) :
    TangentBundle M → X :=
  Quot.lift TangentRep.base (fun _ _ h => h.1)

/-- The kinematic tangent space `T_p M := π_M⁻¹(p)` at `p ∈ M` (Kriegl--Michor 1997, 28.12). -/
def TangentSpace {X : Type v} {A : Type w} (M : ConvenientManifold.{u, v, w} X A)
    (p : X) : Type (max u v w) :=
  {ξ : TangentBundle M // tangentProj M ξ = p}

/-- Fiber component of the tangent bundle chart `Tu_α : TU_α → u_α(U_α) × E_α`
(Kriegl--Michor 1997, 28.12). -/
noncomputable def tmFiberCoord {X : Type v} {A : Type w} (M : ConvenientManifold.{u, v, w} X A)
    (α : A) (ξ : TangentBundle M) : (M.chart α).model.Carrier :=
  let r := Classical.choose (Quot.exists_rep ξ)
  cDeriv ((M.chart α).toFun ∘ (M.chart r.chartIdx).invFun)
    ((M.chart r.chartIdx).toFun r.base) r.vec

/-- The induced chart map `Tu_α : TU_α → u_α(U_α) × E_α` on `TM`
(Kriegl--Michor 1997, 28.12). -/
noncomputable def tangentChartToFun {X : Type v} {A : Type w}
    (M : ConvenientManifold.{u, v, w} X A) (α : A) (ξ : TangentBundle M) :
    (M.chart α).model.Carrier × (M.chart α).model.Carrier :=
  ((M.chart α).toFun (tangentProj M ξ), tmFiberCoord M α ξ)

/-- Fiberwise vector addition on `TM` (for vectors in the same fiber `T_p M`). -/
noncomputable def tangentAdd {X : Type v} {A : Type w} (M : ConvenientManifold.{u, v, w} X A)
    (ξ η : TangentBundle M) : TangentBundle M :=
  let p := tangentProj M ξ
  let α := Classical.choose (M.cover p)
  Quot.mk (TangentRel M)
    ⟨α, p, Classical.choose_spec (M.cover p), tmFiberCoord M α ξ + tmFiberCoord M α η⟩

/-- Fiberwise real scalar multiplication on `TM`. -/
noncomputable def tangentSMul {X : Type v} {A : Type w} (M : ConvenientManifold.{u, v, w} X A)
    (r : ℝ) (ξ : TangentBundle M) : TangentBundle M :=
  let p := tangentProj M ξ
  let α := Classical.choose (M.cover p)
  Quot.mk (TangentRel M)
    ⟨α, p, Classical.choose_spec (M.cover p), r • tmFiberCoord M α ξ⟩

/-- Vector addition on the kinematic tangent space `T_p M`. -/
noncomputable def tangentSpaceAdd {X : Type v} {A : Type w}
    (M : ConvenientManifold.{u, v, w} X A) (p : X)
    (ξ η : TangentSpace M p) : TangentSpace M p :=
  ⟨tangentAdd M ξ.1 η.1, ξ.2⟩

/-- Scalar multiplication on the kinematic tangent space `T_p M`. -/
noncomputable def tangentSpaceSMul {X : Type v} {A : Type w}
    (M : ConvenientManifold.{u, v, w} X A) (p : X)
    (r : ℝ) (ξ : TangentSpace M p) : TangentSpace M p :=
  ⟨tangentSMul M r ξ.1, ξ.2⟩

/-- The differential `dϕ : TM → ℝ` of a smooth function `ϕ : M → ℝ` acting on kinematic
tangent vectors (Kriegl--Michor 1997, 28.15). -/
noncomputable def differential {X : Type v} {A : Type w} (M : ConvenientManifold.{u, v, w} X A)
    (ϕ : X → ℝ) (ξ : TangentBundle M) : ℝ :=
  let r := Classical.choose (Quot.exists_rep ξ)
  cDeriv (ϕ ∘ (M.chart r.chartIdx).invFun) ((M.chart r.chartIdx).toFun r.base) r.vec

/-- The kinematic tangent mapping `Tg : TN → TM` of a smooth map `g : N → M`
(Kriegl--Michor 1997, 28.15). -/
noncomputable def tangentMap {Y : Type v'} {B : Type w'} {X : Type v} {A : Type w}
    (N : ConvenientManifold.{u', v', w'} Y B) (M : ConvenientManifold.{u, v, w} X A)
    (g : Y → X) (ζ : TangentBundle N) : TangentBundle M :=
  let r := Classical.choose (Quot.exists_rep ζ)
  let α := Classical.choose (M.cover (g r.base))
  Quot.mk (TangentRel M)
    ⟨α, g r.base, Classical.choose_spec (M.cover (g r.base)),
     cDeriv ((M.chart α).toFun ∘ g ∘ (N.chart r.chartIdx).invFun)
       ((N.chart r.chartIdx).toFun r.base) r.vec⟩

/-- Smoothness of a mapping `s : N → TM` with respect to the canonical tangent bundle atlas
`(TU_α, Tu_α)` (Kriegl--Michor 1997, 27.2 and 28.12). -/
def IsSmoothToTM {X : Type v} {A : Type w} {Y : Type v'} {B : Type w'}
    (M : ConvenientManifold.{u, v, w} X A) (N : ConvenientManifold.{u', v', w'} Y B)
    (s : Y → TangentBundle M) : Prop :=
  ∀ (q : Y) (α : A), tangentProj M (s q) ∈ (M.chart α).dom →
    ∃ (γ : B) (W : Set Y),
      q ∈ W ∧ W ⊆ (N.chart γ).dom ∧
      (∀ q' ∈ W, tangentProj M (s q') ∈ (M.chart α).dom) ∧
      IsCInftyOpen ((N.chart γ).toFun '' W) ∧
      IsCSmoothMap ((N.chart γ).toFun '' W)
        (tangentChartToFun M α ∘ s ∘ (N.chart γ).invFun)

/-- A kinematic vector field `V ∈ 𝔛(N)`: a smooth section `V : N → TN` of `π_N : TN → N`
(Kriegl--Michor 1997, 32.1). -/
def IsKinematicVectorField {X : Type v} {A : Type w} (N : ConvenientManifold.{u, v, w} X A)
    (V : X → TangentBundle N) : Prop :=
  IsSmoothToTM N N V ∧ ∀ q : X, tangentProj N (V q) = q

/-- Tangent bundle chart transition `Tu_{αβ}(z, y) = (u_{αβ}(z), d(u_{αβ})(z)y)`
(Kriegl--Michor 1997, 28.12). -/
noncomputable def tangentTransition {X : Type v} {A : Type w}
    (M : ConvenientManifold.{u, v, w} X A) (α β : A)
    (p : (M.chart β).model.Carrier × (M.chart β).model.Carrier) :
    (M.chart α).model.Carrier × (M.chart α).model.Carrier :=
  (((M.chart α).toFun ∘ (M.chart β).invFun) p.1,
   cDeriv ((M.chart α).toFun ∘ (M.chart β).invFun) p.1 p.2)

/-- Chart representatives `(x, y; ξ, w)` of elements of the second kinematic tangent bundle
`T(TM)` (Kriegl--Michor 1997, 29.9). -/
structure DoubleTangentRep {X : Type v} {A : Type w}
    (M : ConvenientManifold.{u, v, w} X A) : Type (max u v w) where
  chartIdx : A
  base : X
  base_mem : base ∈ (M.chart chartIdx).dom
  fiberVec : (M.chart chartIdx).model.Carrier
  baseDir : (M.chart chartIdx).model.Carrier
  vertDir : (M.chart chartIdx).model.Carrier

/-- Chart transition identification defining the second kinematic tangent bundle `T(TM)`
(Kriegl--Michor 1997, 28.12 and 29.9). -/
def DoubleTangentRel {X : Type v} {A : Type w} (M : ConvenientManifold.{u, v, w} X A)
    (a b : DoubleTangentRep M) : Prop :=
  a.base = b.base ∧
  a.fiberVec = cDeriv ((M.chart a.chartIdx).toFun ∘ (M.chart b.chartIdx).invFun)
    ((M.chart b.chartIdx).toFun b.base) b.fiberVec ∧
  (a.baseDir, a.vertDir) =
    cDeriv (tangentTransition M a.chartIdx b.chartIdx)
      ((M.chart b.chartIdx).toFun b.base, b.fiberVec) (b.baseDir, b.vertDir)

/-- The second kinematic tangent bundle `T(TM)` of `M` (Kriegl--Michor 1997, 29.9). -/
def DoubleTangentBundle {X : Type v} {A : Type w}
    (M : ConvenientManifold.{u, v, w} X A) : Type (max u v w) :=
  Quot (DoubleTangentRel M)

/-- The kinematic tangent mapping `Ts : TN → T(TM)` of a smooth map `s : N → TM`
(Kriegl--Michor 1997, 28.15 and 37.28). -/
noncomputable def tangentMapToTM {X : Type v} {A : Type w} {Y : Type v'} {B : Type w'}
    (M : ConvenientManifold.{u, v, w} X A) (N : ConvenientManifold.{u', v', w'} Y B)
    (s : Y → TangentBundle M) (ζ : TangentBundle N) : DoubleTangentBundle M :=
  let r := Classical.choose (Quot.exists_rep ζ)
  let p := tangentProj M (s r.base)
  let α := Classical.choose (M.cover p)
  let dloc := cDeriv (tangentChartToFun M α ∘ s ∘ (N.chart r.chartIdx).invFun)
    ((N.chart r.chartIdx).toFun r.base) r.vec
  Quot.mk (DoubleTangentRel M)
    ⟨α, p, Classical.choose_spec (M.cover p), tmFiberCoord M α (s r.base), dloc.1, dloc.2⟩

/-- Target `u_α(U_α) × E_α × E_α × E_α` of the induced chart `T(Tu_α)` on `T(TM)`. -/
def ttmChartTarget {X : Type v} {A : Type w} (M : ConvenientManifold.{u, v, w} X A) (α : A) :
    Set ((M.chart α).model.Carrier × (M.chart α).model.Carrier ×
      (M.chart α).model.Carrier × (M.chart α).model.Carrier) :=
  {q | q.1 ∈ (M.chart α).target}

/-- A linear connection on the kinematic tangent bundle `π_M : TM → M`, specified by its
connector `K : T(TM) → TM`: a smooth map that is a vector bundle homomorphism for both vector
bundle structures `π_{TM} : T(TM) → TM` and `Tπ_M : T(TM) → TM` and satisfies
`K ∘ vl_{TM} = pr₂` (Kriegl--Michor 1997, Lemma 37.26 and 37.27, p. 397). -/
structure LinearConnector {X : Type v} {A : Type w}
    (M : ConvenientManifold.{u, v, w} X A) : Type (max u v w) where
  toFun : DoubleTangentBundle M → TangentBundle M
  proj_eq : ∀ (α : A) (x : X) (hx : x ∈ (M.chart α).dom)
    (y ξ w : (M.chart α).model.Carrier),
    tangentProj M (toFun (Quot.mk (DoubleTangentRel M) ⟨α, x, hx, y, ξ, w⟩)) = x
  smooth : ∀ α : A,
    IsCSmoothMap (ttmChartTarget M α) (fun q =>
      @dite _ (q.1 ∈ (M.chart α).target) (Classical.propDecidable _)
        (fun hq => tangentChartToFun M α (toFun (Quot.mk (DoubleTangentRel M)
          ⟨α, (M.chart α).invFun q.1, (M.chart α).inv_mapsTo hq, q.2.1, q.2.2.1, q.2.2.2⟩)))
        (fun _ => (0, 0)))
  linear₁_add : ∀ (α : A) (x : X) (hx : x ∈ (M.chart α).dom)
    (y ξ₁ w₁ ξ₂ w₂ : (M.chart α).model.Carrier),
    toFun (Quot.mk (DoubleTangentRel M) ⟨α, x, hx, y, ξ₁ + ξ₂, w₁ + w₂⟩) =
      tangentAdd M (toFun (Quot.mk (DoubleTangentRel M) ⟨α, x, hx, y, ξ₁, w₁⟩))
        (toFun (Quot.mk (DoubleTangentRel M) ⟨α, x, hx, y, ξ₂, w₂⟩))
  linear₁_smul : ∀ (α : A) (x : X) (hx : x ∈ (M.chart α).dom) (r : ℝ)
    (y ξ w : (M.chart α).model.Carrier),
    toFun (Quot.mk (DoubleTangentRel M) ⟨α, x, hx, y, r • ξ, r • w⟩) =
      tangentSMul M r (toFun (Quot.mk (DoubleTangentRel M) ⟨α, x, hx, y, ξ, w⟩))
  linear₂_add : ∀ (α : A) (x : X) (hx : x ∈ (M.chart α).dom)
    (y₁ y₂ ξ w₁ w₂ : (M.chart α).model.Carrier),
    toFun (Quot.mk (DoubleTangentRel M) ⟨α, x, hx, y₁ + y₂, ξ, w₁ + w₂⟩) =
      tangentAdd M (toFun (Quot.mk (DoubleTangentRel M) ⟨α, x, hx, y₁, ξ, w₁⟩))
        (toFun (Quot.mk (DoubleTangentRel M) ⟨α, x, hx, y₂, ξ, w₂⟩))
  linear₂_smul : ∀ (α : A) (x : X) (hx : x ∈ (M.chart α).dom) (r : ℝ)
    (y ξ w : (M.chart α).model.Carrier),
    toFun (Quot.mk (DoubleTangentRel M) ⟨α, x, hx, r • y, ξ, r • w⟩) =
      tangentSMul M r (toFun (Quot.mk (DoubleTangentRel M) ⟨α, x, hx, y, ξ, w⟩))
  comp_verticalLift : ∀ (α : A) (x : X) (hx : x ∈ (M.chart α).dom)
    (y w : (M.chart α).model.Carrier),
    toFun (Quot.mk (DoubleTangentRel M) ⟨α, x, hx, y, 0, w⟩) =
      Quot.mk (TangentRel M) ⟨α, x, hx, w⟩

/-- The covariant derivative `∇_V s := K ∘ Ts ∘ V : N → TN → T(TM) → TM` of a smooth map
`s : N → TM` along a kinematic vector field `V ∈ 𝔛(N)`
(Kriegl--Michor 1997, subsection 37.28(1), p. 397). -/
noncomputable def covDeriv {X : Type v} {A : Type w} {Y : Type v'} {B : Type w'}
    (M : ConvenientManifold.{u, v, w} X A) (K : LinearConnector M)
    (N : ConvenientManifold.{u', v', w'} Y B) (s : Y → TangentBundle M)
    (V : Y → TangentBundle N) : Y → TangentBundle M :=
  K.toFun ∘ tangentMapToTM M N s ∘ V

/-- Partial inverse of `(M.chart α).toFun` restricted to a subset `W ⊆ X` containing `p₀`. -/
noncomputable def subChartInv {X : Type v} {A : Type w} (M : ConvenientManifold.{u, v, w} X A)
    (W : Set X) (p₀ : X) (hp₀ : p₀ ∈ W) (α : A) (z : (M.chart α).model.Carrier) :
    {q : X // q ∈ W} :=
  @dite _ ((M.chart α).invFun z ∈ W) (Classical.propDecidable _)
    (fun h => ⟨(M.chart α).invFun z, h⟩) (fun _ => ⟨p₀, hp₀⟩)

/-- Open convenient submanifold determined by a manifold-open subset `W ⊆ X` containing `p₀`
(Kriegl--Michor 1997, 27.11). -/
noncomputable def openSubmanifold {X : Type v} {A : Type w}
    (M : ConvenientManifold.{u, v, w} X A) (W : Set X) (hW : IsManifoldOpen M W)
    (p₀ : X) (hp₀ : p₀ ∈ W) : ConvenientManifold.{u, v, w} {q : X // q ∈ W} A where
  chart α :=
    { dom := {q | q.1 ∈ (M.chart α).dom}
      model := (M.chart α).model
      target := (M.chart α).toFun '' (W ∩ (M.chart α).dom)
      target_open := hW α
      toFun := fun q => (M.chart α).toFun q.1
      invFun := subChartInv M W p₀ hp₀ α
      mapsTo := fun q hq => ⟨q.1, ⟨q.2, hq⟩, rfl⟩
      inv_mapsTo := fun z ⟨q, hq, hzq⟩ =>
        let hinv : (M.chart α).invFun z = q := hzq ▸ (M.chart α).left_inv hq.2
        let hmem : (M.chart α).invFun z ∈ W := hinv.symm ▸ hq.1
        let hval : (subChartInv M W p₀ hp₀ α z).1 = q :=
          (congrArg Subtype.val (
            (@dif_pos ((M.chart α).invFun z ∈ W)
              (Classical.propDecidable _) hmem _ _ _))).trans hinv
        show (subChartInv M W p₀ hp₀ α z).1 ∈ (M.chart α).dom from hval.symm ▸ hq.2
      left_inv := fun q hq =>
        let hinv : (M.chart α).invFun ((M.chart α).toFun q.1) = q.1 := (M.chart α).left_inv hq
        let hmem : (M.chart α).invFun ((M.chart α).toFun q.1) ∈ W := hinv.symm ▸ q.2
        Subtype.ext
          ((congrArg Subtype.val (
            (@dif_pos ((M.chart α).invFun _ ∈ W)
              (Classical.propDecidable _) hmem _ _ _))).trans hinv)
      right_inv := fun z ⟨q, hq, hzq⟩ =>
        let hinv : (M.chart α).invFun z = q := hzq ▸ (M.chart α).left_inv hq.2
        let hmem : (M.chart α).invFun z ∈ W := hinv.symm ▸ hq.1
        (congrArg (fun r : {q : X // q ∈ W} => (M.chart α).toFun r.1)
          ((@dif_pos ((M.chart α).invFun z ∈ W) (Classical.propDecidable _) hmem _ _ _))).trans
          ((congrArg (M.chart α).toFun hinv).trans hzq) }
  cover q := Exists.elim (M.cover q.1) (fun α hα => ⟨α, hα⟩)
  compat α β :=
    let ov : ∀ γ δ : A,
        (fun q : {q : X // q ∈ W} => (M.chart γ).toFun q.1) ''
          ({q | q.1 ∈ (M.chart γ).dom} ∩ {q | q.1 ∈ (M.chart δ).dom}) =
        ((M.chart γ).toFun '' (W ∩ (M.chart γ).dom)) ∩
          ((M.chart γ).toFun '' ((M.chart γ).dom ∩ (M.chart δ).dom)) :=
      fun γ δ => Set.ext (fun z =>
        ⟨fun ⟨q, hq, hzq⟩ => ⟨⟨q.1, ⟨q.2, hq.1⟩, hzq⟩, ⟨q.1, hq, hzq⟩⟩,
         fun ⟨⟨q₁, hq₁, hz₁⟩, ⟨q₂, hq₂, hz₂⟩⟩ =>
          let heq : q₁ = q₂ :=
            ((M.chart γ).left_inv hq₁.2).symm.trans
              ((congrArg (M.chart γ).invFun (hz₁.trans hz₂.symm)).trans
                ((M.chart γ).left_inv hq₂.1))
          ⟨⟨q₁, hq₁.1⟩, ⟨hq₁.2, heq.symm ▸ hq₂.2⟩, hz₁⟩⟩)
    let ovOpen : ∀ γ δ : A,
        IsCInftyOpen ((fun q : {q : X // q ∈ W} => (M.chart γ).toFun q.1) ''
          ({q | q.1 ∈ (M.chart γ).dom} ∩ {q | q.1 ∈ (M.chart δ).dom})) :=
      fun γ δ c hc => (ov γ δ).symm ▸ IsOpen.inter (hW γ c hc) ((M.compat γ δ).1 c hc)
    let ovSmooth : ∀ γ δ : A,
        IsCSmoothMap ((fun q : {q : X // q ∈ W} => (M.chart γ).toFun q.1) ''
          ({q | q.1 ∈ (M.chart γ).dom} ∩ {q | q.1 ∈ (M.chart δ).dom}))
          ((fun q : {q : X // q ∈ W} => (M.chart δ).toFun q.1) ∘
            subChartInv M W p₀ hp₀ γ) :=
      fun γ δ c hc hrange =>
        let heq : ((fun q : {q : X // q ∈ W} => (M.chart δ).toFun q.1) ∘
            subChartInv M W p₀ hp₀ γ) ∘ c =
            ((M.chart δ).toFun ∘ (M.chart γ).invFun) ∘ c :=
          funext (fun t =>
            Exists.elim (hrange ⟨t, rfl⟩) (fun q hqt =>
              let hinv : (M.chart γ).invFun (c t) = q.1 :=
                hqt.2 ▸ (M.chart γ).left_inv hqt.1.1
              let hmem : (M.chart γ).invFun (c t) ∈ W := hinv.symm ▸ q.2
              congrArg (fun r : {q : X // q ∈ W} => (M.chart δ).toFun r.1)
                (
                  (@dif_pos ((M.chart γ).invFun (c t) ∈ W)
                    (Classical.propDecidable _) hmem _ _ _))))
        heq.symm ▸ (M.compat γ δ).2.2.1 c hc
          (fun _ ⟨t, ht⟩ =>
            Exists.elim (hrange ⟨t, ht⟩) (fun q hqt => ⟨q.1, hqt.1, hqt.2⟩))
    let hcomm : ({q : {q : X // q ∈ W} | q.1 ∈ (M.chart α).dom} ∩
        {q | q.1 ∈ (M.chart β).dom}) =
        ({q | q.1 ∈ (M.chart β).dom} ∩ {q | q.1 ∈ (M.chart α).dom}) := Set.inter_comm _ _
    ⟨ovOpen α β, hcomm.symm ▸ ovOpen β α, ovSmooth α β, hcomm.symm ▸ ovSmooth β α⟩
  smoothlyHausdorff _ _ hxy :=
    Exists.elim (M.smoothlyHausdorff (fun h => hxy (Subtype.ext h))) (fun ϕ hϕ =>
      ⟨fun q => ϕ q.1,
       fun α c hc hrange =>
        let heq : ((fun q : {q : X // q ∈ W} => ϕ q.1) ∘ subChartInv M W p₀ hp₀ α) ∘ c =
            (ϕ ∘ (M.chart α).invFun) ∘ c :=
          funext (fun t =>
            Exists.elim (hrange ⟨t, rfl⟩) (fun q hqt =>
              let hinv : (M.chart α).invFun (c t) = q :=
                hqt.2 ▸ (M.chart α).left_inv hqt.1.2
              let hmem : (M.chart α).invFun (c t) ∈ W := hinv.symm ▸ hqt.1.1
              congrArg (fun r : {q : X // q ∈ W} => ϕ r.1)
                (
                  (@dif_pos ((M.chart α).invFun (c t) ∈ W)
                    (Classical.propDecidable _) hmem _ _ _))))
        heq.symm ▸ hϕ.1 α c hc (fun _ ⟨t, ht⟩ =>
          Exists.elim (hrange ⟨t, ht⟩) (fun q hqt =>
            hqt.2 ▸ (M.chart α).mapsTo hqt.1.2)),
       hϕ.2⟩)

/-- Canonical inclusion `TW → TM` of the kinematic tangent bundle of an open submanifold `W`. -/
noncomputable def openSubTangentIncl {X : Type v} {A : Type w}
    (M : ConvenientManifold.{u, v, w} X A) (W : Set X) (hW : IsManifoldOpen M W)
    (p₀ : X) (hp₀ : p₀ ∈ W)
    (ξ : TangentBundle (openSubmanifold M W hW p₀ hp₀)) : TangentBundle M :=
  let r := Classical.choose (Quot.exists_rep ξ)
  let hmem : r.base.1 ∈ (M.chart r.chartIdx).dom := r.base_mem
  Quot.mk (TangentRel M) ⟨r.chartIdx, r.base.1, hmem, r.vec⟩

/-- Canonical identification `T_p W → T_p M` at a point `p ∈ W`. -/
noncomputable def openSubTangentSpaceIncl {X : Type v} {A : Type w}
    (M : ConvenientManifold.{u, v, w} X A) (W : Set X) (hW : IsManifoldOpen M W)
    (p : X) (hp : p ∈ W)
    (ξ : TangentSpace (openSubmanifold M W hW p hp) ⟨p, hp⟩) : TangentSpace M p :=
  ⟨openSubTangentIncl M W hW p hp ξ.1,
   congrArg Subtype.val
     ((congrArg (tangentProj (openSubmanifold M W hW p hp))
       (Classical.choose_spec (Quot.exists_rep ξ.1))).trans ξ.2)⟩

/-- A mapping `H : T_p M → T_p M → ℝ` is the covariant Hessian `Hϕ^∇_p` of `ϕ` at `p` with
respect to `∇` if it is `ℝ`-bilinear on `T_p M` and satisfies
`H(V_p, Z_p) = V_p(dϕ(Z)) - dϕ_p((∇_V Z)_p)` for every manifold-open neighborhood `W` of `p`
and all local kinematic vector fields `V, Z ∈ 𝔛(W)`. -/
def IsCovariantHessianAt {X : Type v} {A : Type w} (M : ConvenientManifold.{u, v, w} X A)
    (K : LinearConnector M) (ϕ : X → ℝ) (p : X)
    (H : TangentSpace M p → TangentSpace M p → ℝ) : Prop :=
  (∀ v₁ v₂ y : TangentSpace M p, H (tangentSpaceAdd M p v₁ v₂) y = H v₁ y + H v₂ y) ∧
  (∀ (r : ℝ) (v y : TangentSpace M p), H (tangentSpaceSMul M p r v) y = r * H v y) ∧
  (∀ v y₁ y₂ : TangentSpace M p, H v (tangentSpaceAdd M p y₁ y₂) = H v y₁ + H v y₂) ∧
  (∀ (r : ℝ) (v y : TangentSpace M p), H v (tangentSpaceSMul M p r y) = r * H v y) ∧
  ∀ (W : Set X) (hW : IsManifoldOpen M W) (hp : p ∈ W),
    let U := openSubmanifold M W hW p hp
    ∀ (V Z : {q : X // q ∈ W} → TangentBundle U),
      ∀ (hV : IsKinematicVectorField U V) (hZ : IsKinematicVectorField U Z),
        let Z' : {q : X // q ∈ W} → TangentBundle M := openSubTangentIncl M W hW p hp ∘ Z
        let x₀ : {q : X // q ∈ W} := ⟨p, hp⟩
        H (openSubTangentSpaceIncl M W hW p hp ⟨V x₀, hV.2 x₀⟩)
          (openSubTangentSpaceIncl M W hW p hp ⟨Z x₀, hZ.2 x₀⟩) =
          differential U (differential M ϕ ∘ Z') (V x₀) -
            differential M ϕ (covDeriv M K U Z' V x₀)

/-- The real line `ℝ` as a convenient vector space. -/
def realConvenientSpace : ConvenientSpace.{0} where
  Carrier := ℝ
  convenient x := fun ⟨_, hB, hMC⟩ =>
    Exists.elim (((NormedSpace.isVonNBounded_iff ℝ).mp hB).exists_pos_norm_le)
      (fun R ⟨hR, hBR⟩ =>
        cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr (fun δ hδ =>
          let ε : ℝ := δ / (2 * R)
          let hε : 0 < ε := div_pos hδ (mul_pos zero_lt_two hR)
          Exists.elim (hMC ε hε) (fun N hN =>
            ⟨N, fun m hm n hn =>
              Exists.elim (hN m hm n hn) (fun b ⟨hb, hxb⟩ =>
                let h1 : dist (x m) (x n) = |ε| * ‖b‖ :=
                  (Real.dist_eq (x m) (x n)).trans
                    ((congrArg norm hxb.symm).trans (norm_smul ε b))
                let h2 : |ε| * ‖b‖ ≤ ε * R :=
                  (abs_of_pos hε).symm ▸ mul_le_mul_of_nonneg_left (hBR b hb) (le_of_lt hε)
                let h3 : ε * R = δ / 2 :=
                  (div_mul_eq_mul_div δ (2 * R) R).trans
                    (mul_div_mul_right δ 2 (ne_of_gt hR))
                lt_of_le_of_lt (h3 ▸ h1.symm ▸ h2) (half_lt_self hδ))⟩))))

/-- Partial inverse of `Subtype.val : I → ℝ` with fallback `⟨t₀, ht₀⟩`. -/
noncomputable def realSubInv (I : Set ℝ) (t₀ : ℝ) (ht₀ : t₀ ∈ I) (t : ℝ) : {s : ℝ // s ∈ I} :=
  @dite _ (t ∈ I) (Classical.propDecidable _) (fun h => ⟨t, h⟩) (fun _ => ⟨t₀, ht₀⟩)

/-- An open subset `I ⊆ ℝ` containing `t₀` as a convenient manifold with its identity chart. -/
noncomputable def openRealManifold (I : Set ℝ) (hI : IsOpen I) (t₀ : ℝ) (ht₀ : t₀ ∈ I) :
    ConvenientManifold.{0, 0, 0} {s : ℝ // s ∈ I} PUnit :=
  let hI_copen : IsCInftyOpen I :=
    fun c hc =>
      Exists.elim (hc 1) (fun d hd =>
        match hd with
        | HasIterCurveDeriv.succ (HasIterCurveDeriv.zero _) hderiv =>
          hI.preimage (continuous_iff_continuousAt.mpr (fun t =>
            let hid : Filter.Tendsto (fun s : ℝ => s) (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds 0) :=
              Filter.tendsto_id.mono_left nhdsWithin_le_nhds
            let h0 : Filter.Tendsto (fun s : ℝ => s • (s⁻¹ • (c (t + s) - c t)))
                (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds ((0 : ℝ) • d t)) :=
              hid.smul (hderiv t)
            let h1 : Filter.Tendsto (fun s : ℝ => c (t + s) - c t)
                (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds 0) :=
              (zero_smul ℝ (d t) ▸ h0).congr'
                (Filter.eventually_of_mem self_mem_nhdsWithin
                  (fun s hs => smul_inv_smul₀ hs (c (t + s) - c t)))
            let h2 : Filter.Tendsto (fun s : ℝ => c (t + s))
                (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (c t)) :=
              (zero_add (c t) ▸ h1.add tendsto_const_nhds).congr
                (fun s => sub_add_cancel (c (t + s)) (c t))
            let h3 : Filter.Tendsto (fun s : ℝ => c (t + s)) (nhds (0 : ℝ)) (nhds (c t)) :=
              Filter.tendsto_iff_forall_eventually_mem.mpr (fun U hU =>
                (mem_nhdsWithin_iff_eventually.mp (h2 hU)).mono (fun s hs =>
                  Classical.byCases
                    (fun h0 : s = 0 =>
                      show c (t + s) ∈ U from h0.symm ▸ (add_zero t).symm ▸ mem_of_mem_nhds hU)
                    (fun hne : s ≠ 0 => hs hne)))
            let h4 : Filter.Tendsto (fun r : ℝ => r - t) (nhds t) (nhds (0 : ℝ)) :=
              sub_self t ▸ (continuous_sub_right t).tendsto t
            (h3.comp h4).congr (fun r => congrArg c (add_sub_cancel t r)))))
  { chart := fun _ =>
      { dom := Set.univ
        model := realConvenientSpace
        target := I
        target_open := hI_copen
        toFun := Subtype.val
        invFun := realSubInv I t₀ ht₀
        mapsTo := fun t _ => t.2
        inv_mapsTo := fun _ _ => Set.mem_univ _
        left_inv := fun t _ => @dif_pos (t.1 ∈ I) (Classical.propDecidable _) t.2 _ _ _
        right_inv := fun t ht => congrArg Subtype.val
          (@dif_pos (t ∈ I) (Classical.propDecidable _) ht _ _ _) }
    cover := fun t => ⟨PUnit.unit, Set.mem_univ t⟩
    compat := fun _ _ =>
      let himg : Subtype.val '' ((Set.univ : Set {s : ℝ // s ∈ I}) ∩ Set.univ) = I :=
        Set.ext (fun t =>
          ⟨fun ⟨s, _, hs⟩ => hs ▸ s.2,
           fun ht => ⟨⟨t, ht⟩, ⟨Set.mem_univ _, Set.mem_univ _⟩, rfl⟩⟩)
      let hid : IsCSmoothMap (Subtype.val '' ((Set.univ : Set {s : ℝ // s ∈ I}) ∩ Set.univ))
          (Subtype.val ∘ realSubInv I t₀ ht₀) :=
        fun c hc hrange =>
          let heq : (Subtype.val ∘ realSubInv I t₀ ht₀) ∘ c = c :=
            funext (fun s =>
              congrArg Subtype.val
                (@dif_pos (c s ∈ I) (Classical.propDecidable _) (himg ▸ hrange ⟨s, rfl⟩) _ _ _))
          heq.symm ▸ hc
      ⟨himg.symm ▸ hI_copen, himg.symm ▸ hI_copen, hid, hid⟩
    smoothlyHausdorff := fun _ _ hxy =>
      ⟨Subtype.val,
       fun _ c hc hrange =>
        let heq : (Subtype.val ∘ realSubInv I t₀ ht₀) ∘ c = c :=
          funext (fun s =>
            congrArg Subtype.val
              (@dif_pos (c s ∈ I) (Classical.propDecidable _) (hrange ⟨s, rfl⟩) _ _ _))
        heq.symm ▸ hc,
       fun h => hxy (Subtype.ext h)⟩ }

/-- The canonical unit kinematic vector field `∂_t` on an open subset `I ⊆ ℝ`. -/
noncomputable def realUnitField (I : Set ℝ) (hI : IsOpen I) (t₀ : ℝ) (ht₀ : t₀ ∈ I) :
    {s : ℝ // s ∈ I} → TangentBundle (openRealManifold I hI t₀ ht₀) :=
  fun t =>
    let hmem : t ∈ ((openRealManifold I hI t₀ ht₀).chart PUnit.unit).dom := Set.mem_univ t
    Quot.mk (TangentRel (openRealManifold I hI t₀ ht₀)) ⟨PUnit.unit, t, hmem, (1 : ℝ)⟩

/-- The velocity vector field `ḟ = TF ∘ ∂_t : I → TM` along a smooth curve `F : I → M`
(Kriegl--Michor 1997, 28.13 and 28.15). -/
noncomputable def curveVelocityField {X : Type v} {A : Type w}
    (M : ConvenientManifold.{u, v, w} X A)
    (I : Set ℝ) (hI : IsOpen I) (t₀ : ℝ) (ht₀ : t₀ ∈ I) (F : {s : ℝ // s ∈ I} → X) :
    {s : ℝ // s ∈ I} → TangentBundle M :=
  fun t => tangentMap (openRealManifold I hI t₀ ht₀) M F (realUnitField I hI t₀ ht₀ t)

/-- Second-order covariant Taylor expansion on convenient manifolds (MathOverflow 497900):
for every convenient manifold `M` with a linear connection `K` on `TM` inducing the covariant
derivative `∇` of Kriegl--Michor (1997, subsection 37.28, p. 397), every smooth function
`ϕ : M → ℝ`, and every smooth curve `f : [0, 1] → M` (extending smoothly to an open
neighborhood `I ⊇ [0, 1]` in `ℝ`), letting `p = f(0)`, `v = ḟ(0) ∈ T_p M`, and
`a = (∇_{∂_t} ḟ)(0)` be the covariant derivative of the velocity vector field along `f` at `0`,
the covariant Hessian `Hϕ^∇_p : T_p M → T_p M → ℝ` exists and is unique, and
`ϕ(f(t)) = ϕ(p) + t dϕ_p(v) + (t^2 / 2) (Hϕ^∇_p(v, v) + dϕ_p(a)) + o(t^2)` as `t → 0`
in `[0, 1]`. -/
theorem main :
    ∀ {X : Type v} {A : Type w} (M : ConvenientManifold.{u, v, w} X A)
      (K : LinearConnector M)
      (ϕ : X → ℝ) (_ : IsSmoothScalar M ϕ)
      (f : Set.Icc (0 : ℝ) 1 → X)
      (I : Set ℝ) (hI : IsOpen I) (hsub : Set.Icc (0 : ℝ) 1 ⊆ I)
      (F : {s : ℝ // s ∈ I} → X)
      (_ : IsManifoldSmooth (openRealManifold I hI 0 (hsub ⟨le_refl 0, zero_le_one⟩)) M F)
      (hFf : ∀ t : Set.Icc (0 : ℝ) 1, F ⟨t.1, hsub t.2⟩ = f t),
    let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_refl 0, zero_le_one⟩⟩
    let s₀ : {s : ℝ // s ∈ I} := ⟨0, hsub t₀.2⟩
    let N := openRealManifold I hI 0 s₀.2
    let p : X := f t₀
    let fdot := curveVelocityField M I hI 0 s₀.2 F
    let hvel : tangentProj M (fdot s₀) = p :=
      (congrArg F (congrArg (tangentProj N)
        (Classical.choose_spec
          (Quot.exists_rep (realUnitField I hI 0 s₀.2 s₀))))).trans (hFf t₀)
    let vel : TangentSpace M p := ⟨fdot s₀, hvel⟩
    let a : TangentBundle M :=
      covDeriv M K N fdot (realUnitField I hI 0 s₀.2) s₀
    (∃! H : TangentSpace M p → TangentSpace M p → ℝ, IsCovariantHessianAt M K ϕ p H) ∧
    (∀ H : TangentSpace M p → TangentSpace M p → ℝ,
      IsCovariantHessianAt M K ϕ p H →
      Asymptotics.IsLittleO (nhds t₀)
        (fun t : Set.Icc (0 : ℝ) 1 =>
          ϕ (f t) - (ϕ p + (t : ℝ) * differential M ϕ vel.1 +
            ((t : ℝ) ^ 2 / 2) * (H vel vel + differential M ϕ a)))
        (fun t : Set.Icc (0 : ℝ) 1 => (t : ℝ) ^ 2)) := by
  sorry

end OMA.S_mo_497900
