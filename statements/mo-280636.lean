import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Topology.Separation.Hausdorff

namespace OMA.S_mo_280636

/-- The standard `k`-dimensional corner model `[0, ∞)^k ⊆ ℝ^k`. -/
def Quadrant (k : ℕ) : Set (Fin k → ℝ) :=
  {x : Fin k → ℝ | ∀ i : Fin k, 0 ≤ x i}

/-- A map `f : ℝ^k → ℝ^l` is smooth on `U ⊆ ℝ^k` in the sense of manifolds with corners if
near every point of `U` it agrees with a `C^∞` map defined on an open neighborhood in `ℝ^k`. -/
def IsCornerSmoothOn {k l : ℕ} (U : Set (Fin k → ℝ))
    (f : (Fin k → ℝ) → (Fin l → ℝ)) : Prop :=
  ∀ x ∈ U, ∃ (W : Set (Fin k → ℝ)) (g : (Fin k → ℝ) → (Fin l → ℝ)),
    IsOpen W ∧ x ∈ W ∧ ContDiffOn ℝ ⊤ g W ∧ ∀ y ∈ U ∩ W, f y = g y

/-- Smoothness of a local coordinate expression from a corner chart `φ₁` to `φ₂`. -/
def CornerTransitionSmooth {k₁ k₂ : ℕ} {P₁ P₂ : Type}
    [TopologicalSpace P₁] [TopologicalSpace P₂]
    (φ₁ : OpenPartialHomeomorph P₁ (Quadrant k₁))
    (φ₂ : OpenPartialHomeomorph P₂ (Quadrant k₂))
    (f : P₁ → P₂) : Prop :=
  ∃ h : (Fin k₁ → ℝ) → (Fin k₂ → ℝ),
    IsCornerSmoothOn
      (Subtype.val '' (φ₁.target ∩ φ₁.symm ⁻¹' (f ⁻¹' φ₂.source))) h ∧
    ∀ y ∈ φ₁.target ∩ φ₁.symm ⁻¹' (f ⁻¹' φ₂.source),
      h y.1 = (φ₂ (f (φ₁.symm y))).1

/-- A smooth `k`-manifold with corners (Lipyanskiy, arXiv:1409.1121): a Hausdorff,
second-countable space covered by smoothly compatible open charts into `[0, ∞)^k`. -/
structure CornerManifold (k : ℕ) where
  Carrier : Type
  top : TopologicalSpace Carrier
  hausdorff : @T2Space Carrier top
  secondCountable : @SecondCountableTopology Carrier top
  atlas : Set (@OpenPartialHomeomorph Carrier (Quadrant k) top inferInstance)
  cover : ∀ p : Carrier, ∃ φ ∈ atlas, p ∈ φ.source
  compat : ∀ φ₁ ∈ atlas, ∀ φ₂ ∈ atlas,
    @CornerTransitionSmooth k k Carrier Carrier top top φ₁ φ₂ id ∧
    @CornerTransitionSmooth k k Carrier Carrier top top φ₂ φ₁ id

instance instTopCorner {k : ℕ} (M : CornerManifold k) : TopologicalSpace M.Carrier :=
  M.top

/-- Smooth map between manifolds with corners. -/
def IsCornerSmoothMap {k₁ k₂ : ℕ} (M₁ : CornerManifold k₁) (M₂ : CornerManifold k₂)
    (f : M₁.Carrier → M₂.Carrier) : Prop :=
  Continuous f ∧
  ∀ φ₁ ∈ M₁.atlas, ∀ φ₂ ∈ M₂.atlas, CornerTransitionSmooth φ₁ φ₂ f

/-- Smooth diffeomorphism between `k`-manifolds with corners. -/
structure CornerDiffeo {k : ℕ} (M₁ M₂ : CornerManifold k) where
  toFun : M₁.Carrier → M₂.Carrier
  invFun : M₂.Carrier → M₁.Carrier
  left_inv : Function.LeftInverse invFun toFun
  right_inv : Function.RightInverse invFun toFun
  smooth_to : IsCornerSmoothMap M₁ M₂ toFun
  smooth_inv : IsCornerSmoothMap M₂ M₁ invFun

/-- Predicate asserting that `MN` is the Cartesian product `M × N` of a `p`-manifold with
corners `M` and a `q`-manifold with corners `N` with its product smooth corner structure. -/
def IsCornerProduct {p q : ℕ} (M : CornerManifold p) (N : CornerManifold q)
    (MN : CornerManifold (p + q)) (e : MN.Carrier ≃ M.Carrier × N.Carrier) : Prop :=
  IsCornerSmoothMap MN M (Prod.fst ∘ e) ∧
  IsCornerSmoothMap MN N (Prod.snd ∘ e) ∧
  ∀ {r : ℕ} (L : CornerManifold r) (f : L.Carrier → M.Carrier) (g : L.Carrier → N.Carrier),
    IsCornerSmoothMap L M f → IsCornerSmoothMap L N g →
    IsCornerSmoothMap L MN (fun z => e.symm (f z, g z))

/-- A finite-dimensional smooth manifold without boundary (Hausdorff and second-countable). -/
structure SmoothManifold where
  dim : ℕ
  Carrier : Type
  top : TopologicalSpace Carrier
  hausdorff : @T2Space Carrier top
  secondCountable : @SecondCountableTopology Carrier top
  atlas : Set (@OpenPartialHomeomorph Carrier (Fin dim → ℝ) top inferInstance)
  cover : ∀ x : Carrier, ∃ ψ ∈ atlas, x ∈ ψ.source
  compat : ∀ ψ₁ ∈ atlas, ∀ ψ₂ ∈ atlas,
    ContDiffOn ℝ ⊤ (ψ₂ ∘ ψ₁.symm) (ψ₁.target ∩ ψ₁.symm ⁻¹' ψ₂.source) ∧
    ContDiffOn ℝ ⊤ (ψ₁ ∘ ψ₂.symm) (ψ₂.target ∩ ψ₂.symm ⁻¹' ψ₁.source)

instance instTopSmooth (X : SmoothManifold) : TopologicalSpace X.Carrier :=
  X.top

/-- Smooth map `f : X → Y` between smooth manifolds without boundary. -/
structure ManifoldSmoothMap (X Y : SmoothManifold) where
  toFun : X.Carrier → Y.Carrier
  continuous_toFun : Continuous toFun
  smooth_in_charts : ∀ ψ₁ ∈ X.atlas, ∀ ψ₂ ∈ Y.atlas,
    ContDiffOn ℝ ⊤ (ψ₂ ∘ toFun ∘ ψ₁.symm)
      (ψ₁.target ∩ ψ₁.symm ⁻¹' (toFun ⁻¹' ψ₂.source))

/-- Smoothness of a map `σ : M → X` from a `k`-manifold with corners to a smooth manifold. -/
def IsSmoothFromCorner {k : ℕ} (M : CornerManifold k) (X : SmoothManifold)
    (σ : M.Carrier → X.Carrier) : Prop :=
  Continuous σ ∧
  ∀ φ ∈ M.atlas, ∀ ψ ∈ X.atlas,
    ∃ h : (Fin k → ℝ) → (Fin X.dim → ℝ),
      IsCornerSmoothOn
        (Subtype.val '' (φ.target ∩ φ.symm ⁻¹' (σ ⁻¹' ψ.source))) h ∧
      ∀ y ∈ φ.target ∩ φ.symm ⁻¹' (σ ⁻¹' ψ.source),
        h y.1 = ψ (σ (φ.symm y))

/-- Cartesian product structure `X × Y` on smooth manifolds without boundary, equipped with
its universal smooth property, induced product maps `f × g`, and associativity isomorphism. -/
structure ManifoldProducts where
  prod : SmoothManifold → SmoothManifold → SmoothManifold
  dim_eq : ∀ X Y, (prod X Y).dim = X.dim + Y.dim
  equiv : ∀ X Y, (prod X Y).Carrier ≃ X.Carrier × Y.Carrier
  fst : ∀ X Y, ManifoldSmoothMap (prod X Y) X
  fst_spec : ∀ X Y z, (fst X Y).toFun z = (equiv X Y z).1
  snd : ∀ X Y, ManifoldSmoothMap (prod X Y) Y
  snd_spec : ∀ X Y z, (snd X Y).toFun z = (equiv X Y z).2
  pair_smooth : ∀ {W X Y} (f : ManifoldSmoothMap W X) (g : ManifoldSmoothMap W Y),
    ∃ fg : ManifoldSmoothMap W (prod X Y),
      ∀ w, equiv X Y (fg.toFun w) = (f.toFun w, g.toFun w)
  mapProd : ∀ {X X' Y Y'}, ManifoldSmoothMap X X' → ManifoldSmoothMap Y Y' →
    ManifoldSmoothMap (prod X Y) (prod X' Y')
  mapProd_spec : ∀ {X X' Y Y'} (f : ManifoldSmoothMap X X') (g : ManifoldSmoothMap Y Y') z,
    equiv X' Y' ((mapProd f g).toFun z) =
      (f.toFun (equiv X Y z).1, g.toFun (equiv X Y z).2)
  assoc : ∀ X Y Z, ManifoldSmoothMap (prod (prod X Y) Z) (prod X (prod Y Z))
  assoc_spec : ∀ X Y Z w,
    (equiv X (prod Y Z) ((assoc X Y Z).toFun w)).1 =
      (equiv X Y (equiv (prod X Y) Z w).1).1 ∧
    equiv Y Z (equiv X (prod Y Z) ((assoc X Y Z).toFun w)).2 =
      ((equiv X Y (equiv (prod X Y) Z w).1).2, (equiv (prod X Y) Z w).2)

/-- A geometric `k`-chain generator on `X`: a smooth map `σ : M → X` from a compact connected
`k`-manifold with corners `M`. -/
structure ChainGen (k : ℕ) (X : SmoothManifold) where
  dom : CornerManifold k
  compact_dom : CompactSpace dom.Carrier
  connected_dom : ConnectedSpace dom.Carrier
  map : dom.Carrier → X.Carrier
  smooth_map : IsSmoothFromCorner dom X map

/-- Two geometric `k`-chain generators are isomorphic if there is a smooth diffeomorphism
`h : M₁ ≃ M₂` of manifolds with corners with `σ₂ ∘ h = σ₁`. -/
def ChainGenIso {k : ℕ} {X : SmoothManifold} (s₁ s₂ : ChainGen k X) : Prop :=
  ∃ h : CornerDiffeo s₁.dom s₂.dom, ∀ p : s₁.dom.Carrier, s₂.map (h.toFun p) = s₁.map p

/-- Free `𝔽₂`-vector space generated by isomorphism classes of smooth maps `M → X` from
compact connected `k`-manifolds with corners. -/
abbrev FreeGC (k : ℕ) (X : SmoothManifold) : Type 1 :=
  Quot (@ChainGenIso k X) →₀ ZMod 2

/-- Basis vector `[s] ∈ FreeGC k X` attached to a connected geometric `k`-chain `s`. -/
noncomputable def singleGen {k : ℕ} {X : SmoothManifold} (s : ChainGen k X) : FreeGC k X :=
  Finsupp.single (Quot.mk ChainGenIso s) 1

/-- Local boundary branch representatives `(p, φ, i)` of a `(k + 1)`-manifold with corners
`M`, consisting of `p ∈ M`, a chart `φ ∈ M.atlas` around `p`, and `(φ p)_i = 0`. -/
def BoundaryBranch {k : ℕ} (M : CornerManifold (k + 1)) : Type :=
  {t : M.Carrier × OpenPartialHomeomorph M.Carrier (Quadrant (k + 1)) × Fin (k + 1) //
    t.2.1 ∈ M.atlas ∧ t.1 ∈ t.2.1.source ∧ (t.2.1 t.1).1 t.2.2 = 0}

/-- Two boundary branch representatives define the same point of Lipyanskiy's boundary `∂M`
if they lie over the same point `p ∈ M` and cut out the same local facet near `p`. -/
def SameBoundaryBranch {k : ℕ} {M : CornerManifold (k + 1)}
    (t₁ t₂ : BoundaryBranch M) : Prop :=
  t₁.1.1 = t₂.1.1 ∧
  ∃ U : Set M.Carrier, IsOpen U ∧ t₁.1.1 ∈ U ∧
    U ⊆ t₁.1.2.1.source ∩ t₂.1.2.1.source ∧
    ∀ q ∈ U, (t₁.1.2.1 q).1 t₁.1.2.2 = 0 ↔ (t₂.1.2.1 q).1 t₂.1.2.2 = 0

/-- Specification that `C : Fin l → ChainGen k X` lists the connected components of the
geometric boundary `∂s : ∂M → X` of `s : ChainGen (k + 1) X`, with the induced corner charts
obtained by omitting the vanishing coordinate `i` via `i.succAbove`. -/
def IsBoundaryComponents {k : ℕ} {X : SmoothManifold} (s : ChainGen (k + 1) X)
    (l : ℕ) (C : Fin l → ChainGen k X)
    (ι : ∀ r : Fin l, (C r).dom.Carrier → BoundaryBranch s.dom) : Prop :=
  (∀ (r : Fin l) (x : (C r).dom.Carrier), (C r).map x = s.map (ι r x).1.1) ∧
  (∀ (r₁ r₂ : Fin l) (x₁ : (C r₁).dom.Carrier) (x₂ : (C r₂).dom.Carrier),
    SameBoundaryBranch (ι r₁ x₁) (ι r₂ x₂) →
      ∃ hr : r₁ = r₂, hr ▸ x₁ = x₂) ∧
  (∀ t : BoundaryBranch s.dom, ∃ (r : Fin l) (x : (C r).dom.Carrier),
    SameBoundaryBranch (ι r x) t) ∧
  ∀ (r : Fin l) (x : (C r).dom.Carrier),
    let φ := (ι r x).1.2.1
    let i := (ι r x).1.2.2
    ∃ ψ ∈ (C r).dom.atlas, x ∈ ψ.source ∧
      (∀ y ∈ ψ.source, ∃ (q : s.dom.Carrier) (hq : q ∈ φ.source)
        (h0 : (φ q).1 i = 0),
        SameBoundaryBranch (ι r y) ⟨(q, φ, i), (ι r x).2.1, hq, h0⟩ ∧
        (ψ y).1 = i.removeNth (φ q).1) ∧
      ∀ (q : s.dom.Carrier) (hq : q ∈ φ.source) (h0 : (φ q).1 i = 0),
        (∀ u : Quadrant k, u.1 = i.removeNth (φ q).1 → u ∈ ψ.target) →
        ∃ y ∈ ψ.source,
          SameBoundaryBranch (ι r y) ⟨(q, φ, i), (ι r x).2.1, hq, h0⟩

/-- `bdyFree` is the geometric boundary map on free chains, sending each connected generator
`s` to the formal sum of the connected components of `∂s`. -/
def IsBoundaryFreeOp (bdyFree : ∀ (k : ℕ) (X : SmoothManifold),
    FreeGC (k + 1) X →ₗ[ZMod 2] FreeGC k X) : Prop :=
  ∀ (k : ℕ) (X : SmoothManifold) (s : ChainGen (k + 1) X),
    ∃ (l : ℕ) (C : Fin l → ChainGen k X)
      (ι : ∀ r : Fin l, (C r).dom.Carrier → BoundaryBranch s.dom),
      IsBoundaryComponents s l C ι ∧
      bdyFree k X (singleGen s) = ∑ r : Fin l, singleGen (C r)

/-- Subspace of unoriented trivial chains: connected chains `σ : M → X` admitting a
fixed-point-free smooth involution `ρ : M ≃ M` with `σ ∘ ρ = σ` (mod-`2` trivial chains,
which account for self-paired components of `∂²M`). -/
noncomputable def TrivSub (k : ℕ) (X : SmoothManifold) : Submodule (ZMod 2) (FreeGC k X) :=
  Submodule.span (ZMod 2)
    {c : FreeGC k X | ∃ (s : ChainGen k X) (ρ : CornerDiffeo s.dom s.dom),
      (∀ p, ρ.toFun p ≠ p) ∧ (∀ p, ρ.toFun (ρ.toFun p) = p) ∧
      (∀ p, s.map (ρ.toFun p) = s.map p) ∧ c = singleGen s}

/-- A formal `k`-chain `c ∈ FreeGC k X` has small image if the union of images of its
summands is covered by the image of a smooth map `g : N → X` from a (not necessarily compact)
smooth manifold with corners `N` of strictly smaller dimension `j < k`. -/
def HasSmallImage {k : ℕ} {X : SmoothManifold} (c : FreeGC k X) : Prop :=
  c = 0 ∨
  ∃ (j : ℕ) (N : CornerManifold j) (g : N.Carrier → X.Carrier),
    j < k ∧ IsSmoothFromCorner N X g ∧
    ∀ a ∈ c.support, ∀ s : ChainGen k X, Quot.mk ChainGenIso s = a →
      Set.range s.map ⊆ Set.range g

/-- A formal `k`-chain `c` is degenerate if `c` has small image and `∂c` decomposes as the
sum of a trivial chain and a chain with small image (Lipyanskiy, arXiv:1409.1121, Sec. 3). -/
def IsDegenerateChain (bdyFree : ∀ (k : ℕ) (X : SmoothManifold),
    FreeGC (k + 1) X →ₗ[ZMod 2] FreeGC k X) :
    ∀ {k : ℕ} {X : SmoothManifold}, FreeGC k X → Prop
  | 0, _, c => HasSmallImage c
  | k + 1, X, c =>
      HasSmallImage c ∧
      ∃ t ∈ TrivSub k X, ∃ d : FreeGC k X,
        HasSmallImage d ∧ bdyFree k X c = t + d

/-- Subspace of negligible (trivial plus degenerate) `k`-chains on `X`. -/
noncomputable def NeglSub (bdyFree : ∀ (k : ℕ) (X : SmoothManifold),
    FreeGC (k + 1) X →ₗ[ZMod 2] FreeGC k X)
    (k : ℕ) (X : SmoothManifold) : Submodule (ZMod 2) (FreeGC k X) :=
  TrivSub k X ⊔ Submodule.span (ZMod 2) {c : FreeGC k X | IsDegenerateChain bdyFree c}

/-- Lipyanskiy's geometric chain complex space `GC_k(X)` over `𝔽₂`. -/
abbrev GC (bdyFree : ∀ (k : ℕ) (X : SmoothManifold),
    FreeGC (k + 1) X →ₗ[ZMod 2] FreeGC k X)
    (k : ℕ) (X : SmoothManifold) : Type 1 :=
  FreeGC k X ⧸ NeglSub bdyFree k X

/-- Quotient class `[s] ∈ GC_k(X)` of a connected geometric `k`-chain generator `s`. -/
noncomputable def classOf (bdyFree : ∀ (k : ℕ) (X : SmoothManifold),
    FreeGC (k + 1) X →ₗ[ZMod 2] FreeGC k X)
    {k : ℕ} {X : SmoothManifold} (s : ChainGen k X) : GC bdyFree k X :=
  Submodule.Quotient.mk (singleGen s)

/-- A system of geometric chain operations `(∂, f_*, ×)` on `GC_*(X)`: induced boundary
`∂ : GC_{k+1}(X) → GC_k(X)` with `∂² = 0`, functorial pushforward `f_* : GC_k(X) → GC_k(Y)`
given by postcomposition, and the natural associative exterior product chain map
`GC_p(X) ⊗ GC_q(Y) → GC_{p+q}(X × Y)` given by multiplying chains on the nose. -/
structure GeometricChainSystem (P : ManifoldProducts) where
  bdyFree : ∀ (k : ℕ) (X : SmoothManifold), FreeGC (k + 1) X →ₗ[ZMod 2] FreeGC k X
  bdyFree_spec : IsBoundaryFreeOp bdyFree
  bdy : ∀ (k : ℕ) (X : SmoothManifold),
    GC bdyFree (k + 1) X →ₗ[ZMod 2] GC bdyFree k X
  bdy_mk : ∀ (k : ℕ) (X : SmoothManifold) (c : FreeGC (k + 1) X),
    bdy k X (Submodule.Quotient.mk c) = Submodule.Quotient.mk (bdyFree k X c)
  bdy_bdy : ∀ (k : ℕ) (X : SmoothManifold) (x : GC bdyFree (k + 2) X),
    bdy k X (bdy (k + 1) X x) = 0
  push : ∀ (k : ℕ) {X Y : SmoothManifold},
    ManifoldSmoothMap X Y → (GC bdyFree k X →ₗ[ZMod 2] GC bdyFree k Y)
  push_gen : ∀ (k : ℕ) {X Y : SmoothManifold} (f : ManifoldSmoothMap X Y)
    (s : ChainGen k X) (hfs : IsSmoothFromCorner s.dom Y (f.toFun ∘ s.map)),
    push k f (classOf bdyFree s) =
      classOf bdyFree ⟨s.dom, s.compact_dom, s.connected_dom, f.toFun ∘ s.map, hfs⟩
  push_bdy : ∀ (k : ℕ) {X Y : SmoothManifold} (f : ManifoldSmoothMap X Y)
    (x : GC bdyFree (k + 1) X),
    push k f (bdy k X x) = bdy k Y (push (k + 1) f x)
  prod : ∀ (p q n : ℕ), p + q = n → ∀ (X Y : SmoothManifold),
    TensorProduct (ZMod 2) (GC bdyFree p X) (GC bdyFree q Y) →ₗ[ZMod 2]
      GC bdyFree n (P.prod X Y)
  prod_gen : ∀ (p q : ℕ) (X Y : SmoothManifold)
    (s : ChainGen p X) (t : ChainGen q Y) (st : ChainGen (p + q) (P.prod X Y))
    (e : st.dom.Carrier ≃ s.dom.Carrier × t.dom.Carrier),
    IsCornerProduct s.dom t.dom st.dom e →
    (∀ z, P.equiv X Y (st.map z) = (s.map (e z).1, t.map (e z).2)) →
    prod p q (p + q) rfl X Y (TensorProduct.tmul (ZMod 2) (classOf bdyFree s)
      (classOf bdyFree t)) = classOf bdyFree st
  prod_eq : ∀ {p q n : ℕ} (h₁ h₂ : p + q = n) (X Y : SmoothManifold),
    prod p q n h₁ X Y = prod p q n h₂ X Y
  prod_nat : ∀ {p q n : ℕ} (h : p + q = n) {X X' Y Y' : SmoothManifold}
    (f : ManifoldSmoothMap X X') (g : ManifoldSmoothMap Y Y')
    (u : TensorProduct (ZMod 2) (GC bdyFree p X) (GC bdyFree q Y)),
    push n (P.mapProd f g) (prod p q n h X Y u) =
      prod p q n h X' Y' (TensorProduct.map (push p f) (push q g) u)
  prod_assoc : ∀ {p q r pq qr n : ℕ} (hpq : p + q = pq) (hqr : q + r = qr)
    (h₁ : pq + r = n) (h₂ : p + qr = n) (X Y Z : SmoothManifold)
    (a : GC bdyFree p X) (b : GC bdyFree q Y) (c : GC bdyFree r Z),
    push n (P.assoc X Y Z) (prod pq r n h₁ (P.prod X Y) Z
      (TensorProduct.tmul (ZMod 2) (prod p q pq hpq X Y
        (TensorProduct.tmul (ZMod 2) a b)) c)) =
    prod p qr n h₂ X (P.prod Y Z) (TensorProduct.tmul (ZMod 2) a
      (prod q r qr hqr Y Z (TensorProduct.tmul (ZMod 2) b c)))

/-- Degree-`n` component `⨁_{p+q=n} GC_p(X) ⊗_{𝔽₂} GC_q(Y)` of `GC_*(X) ⊗ GC_*(Y)`. -/
abbrev SysTensor {P : ManifoldProducts} (S : GeometricChainSystem P)
    (X Y : SmoothManifold) (n : ℕ) : Type 1 :=
  ∀ pq : {ab : ℕ × ℕ // ab.1 + ab.2 = n},
    TensorProduct (ZMod 2) (GC S.bdyFree pq.1.1 X) (GC S.bdyFree pq.1.2 Y)

/-- Finite support indexing for `⨁_{p+q=n}` via `Fin (n + 1)`. -/
def splitIndex (n : ℕ) (i : Fin (n + 1)) : {ab : ℕ × ℕ // ab.1 + ab.2 = n} :=
  ⟨(i.1, n - i.1), Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)⟩

/-- Total degree-`n` exterior product `(GC_*(X) ⊗ GC_*(Y))_n → GC_n(X × Y)`. -/
noncomputable def totalProd {P : ManifoldProducts} (S : GeometricChainSystem P)
    (X Y : SmoothManifold) (n : ℕ) :
    SysTensor S X Y n →ₗ[ZMod 2] GC S.bdyFree n (P.prod X Y) :=
  ∑ i : Fin (n + 1),
    (S.prod (splitIndex n i).1.1 (splitIndex n i).1.2 n (splitIndex n i).2 X Y).comp
      (LinearMap.proj (splitIndex n i))

/-- Induced pushforward `(f_* ⊗ g_*)_n` on `(GC_*(X) ⊗ GC_*(Y))_n`. -/
noncomputable def tensorPush {P : ManifoldProducts} (S : GeometricChainSystem P)
    {X X' Y Y' : SmoothManifold} (f : ManifoldSmoothMap X X') (g : ManifoldSmoothMap Y Y')
    (n : ℕ) : SysTensor S X Y n →ₗ[ZMod 2] SysTensor S X' Y' n :=
  LinearMap.pi fun pq =>
    (TensorProduct.map (S.push pq.1.1 f) (S.push pq.1.2 g)).comp (LinearMap.proj pq)

/-- Left-side differential `∂ ⊗ id` contribution to `(GC_*(X) ⊗ GC_*(Y))_{n+1} → _n`. -/
noncomputable def tensorBdyLeft {P : ManifoldProducts} (S : GeometricChainSystem P)
    (X Y : SmoothManifold) (n : ℕ) :
    SysTensor S X Y (n + 1) →ₗ[ZMod 2] SysTensor S X Y n :=
  LinearMap.pi fun pq =>
    (TensorProduct.map (S.bdy pq.1.1 X) LinearMap.id).comp
      (LinearMap.proj (⟨(pq.1.1 + 1, pq.1.2),
        (Nat.succ_add pq.1.1 pq.1.2).trans (congrArg Nat.succ pq.2)⟩ :
        {ab : ℕ × ℕ // ab.1 + ab.2 = n + 1}))

/-- Right-side differential `id ⊗ ∂` contribution to `(GC_*(X) ⊗ GC_*(Y))_{n+1} → _n`. -/
noncomputable def tensorBdyRight {P : ManifoldProducts} (S : GeometricChainSystem P)
    (X Y : SmoothManifold) (n : ℕ) :
    SysTensor S X Y (n + 1) →ₗ[ZMod 2] SysTensor S X Y n :=
  LinearMap.pi fun pq =>
    (TensorProduct.map LinearMap.id (S.bdy pq.1.2 Y)).comp
      (LinearMap.proj (⟨(pq.1.1, pq.1.2 + 1),
        (Nat.add_succ pq.1.1 pq.1.2).trans (congrArg Nat.succ pq.2)⟩ :
        {ab : ℕ × ℕ // ab.1 + ab.2 = n + 1}))

/-- Tensor-product boundary map `∂ ⊗ id + id ⊗ ∂` on `GC_*(X) ⊗ GC_*(Y)` over `𝔽₂`. -/
noncomputable def tensorBdy {P : ManifoldProducts} (S : GeometricChainSystem P)
    (X Y : SmoothManifold) (n : ℕ) :
    SysTensor S X Y (n + 1) →ₗ[ZMod 2] SysTensor S X Y n :=
  tensorBdyLeft S X Y n + tensorBdyRight S X Y n

/-- Compatibility of the total exterior product with the boundary maps (Leibniz rule). -/
def ProductIsChainMap {P : ManifoldProducts} (S : GeometricChainSystem P) : Prop :=
  ∀ (X Y : SmoothManifold) (n : ℕ) (u : SysTensor S X Y (n + 1)),
    S.bdy n (P.prod X Y) (totalProd S X Y (n + 1) u) =
      totalProd S X Y n (tensorBdy S X Y n u)

/-- Two chain maps `F, G` on a nonnegatively graded `𝔽₂`-chain complex `(C_*, d)` are chain
homotopic if `d H + H d = F - G`. -/
def ChainHomotopic {C : ℕ → Type 1} [∀ n, AddCommMonoid (C n)]
    [∀ n, Module (ZMod 2) (C n)]
    (d : ∀ n, C (n + 1) →ₗ[ZMod 2] C n)
    (F G : ∀ n, C n →ₗ[ZMod 2] C n) : Prop :=
  ∃ H : ∀ n, C n →ₗ[ZMod 2] C (n + 1),
    G 0 + d 0 ∘ₗ H 0 = F 0 ∧
    ∀ n, G (n + 1) + (d (n + 1) ∘ₗ H (n + 1) + H n ∘ₗ d n) = F (n + 1)

/-- An associative natural Alexander-Whitney chain map
`AW : GC_*(X × Y) → GC_*(X) ⊗ GC_*(Y)` giving a chain-homotopy inverse to the exterior
product `GC_*(X) ⊗ GC_*(Y) → GC_*(X × Y)`. -/
structure AlexanderWhitneyMap {P : ManifoldProducts} (S : GeometricChainSystem P) where
  aw : ∀ (X Y : SmoothManifold) (n : ℕ),
    GC S.bdyFree n (P.prod X Y) →ₗ[ZMod 2] SysTensor S X Y n
  chain_map : ∀ (X Y : SmoothManifold) (n : ℕ)
    (z : GC S.bdyFree (n + 1) (P.prod X Y)),
    tensorBdy S X Y n (aw X Y (n + 1) z) =
      aw X Y n (S.bdy n (P.prod X Y) z)
  natural : ∀ {X X' Y Y' : SmoothManifold}
    (f : ManifoldSmoothMap X X') (g : ManifoldSmoothMap Y Y') (n : ℕ)
    (z : GC S.bdyFree n (P.prod X Y)),
    tensorPush S f g n (aw X Y n z) =
      aw X' Y' n (S.push n (P.mapProd f g) z)
  coassoc : ∀ (X Y Z : SmoothManifold) {p q r pq qr n : ℕ}
    (hpq : p + q = pq) (hqr : q + r = qr) (h₁ : pq + r = n) (h₂ : p + qr = n)
    (z : GC S.bdyFree n (P.prod (P.prod X Y) Z)),
    TensorProduct.map (LinearMap.proj ⟨(p, q), hpq⟩ ∘ₗ aw X Y pq) LinearMap.id
      (aw (P.prod X Y) Z n z ⟨(pq, r), h₁⟩) =
    (TensorProduct.assoc (ZMod 2) (GC S.bdyFree p X) (GC S.bdyFree q Y)
      (GC S.bdyFree r Z)).symm
      (TensorProduct.map LinearMap.id (LinearMap.proj ⟨(q, r), hqr⟩ ∘ₗ aw Y Z qr)
        (aw X (P.prod Y Z) n (S.push n (P.assoc X Y Z) z) ⟨(p, qr), h₂⟩))
  right_homotopy_inv : ∀ (X Y : SmoothManifold),
    ChainHomotopic (C := fun n => GC S.bdyFree n (P.prod X Y))
      (fun n => S.bdy n (P.prod X Y))
      (fun n => totalProd S X Y n ∘ₗ aw X Y n) (fun _ => LinearMap.id)
  left_homotopy_inv : ∀ (X Y : SmoothManifold),
    ChainHomotopic (C := SysTensor S X Y) (tensorBdy S X Y)
      (fun n => aw X Y n ∘ₗ totalProd S X Y n) (fun _ => LinearMap.id)

/-- For Lipyanskiy's geometric chain complex `GC_*(X)` over `𝔽₂` on smooth manifolds, does
there exist an associative natural transformation `AW : GC_*(X × Y) → GC_*(X) ⊗ GC_*(Y)`
of chain complexes forming a chain-homotopy inverse to the exterior product map
`GC_*(X) ⊗ GC_*(Y) → GC_*(X × Y)`? -/
theorem main :
    ∀ (P : ManifoldProducts) (S : GeometricChainSystem P),
      ProductIsChainMap S → Nonempty (AlexanderWhitneyMap S) := by
  sorry

end OMA.S_mo_280636
