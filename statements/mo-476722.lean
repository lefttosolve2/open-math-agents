import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Is the map $G^g/G \to \operatorname{Bun}_G X$ locally an isomorphism in good cases?

Source: https://mathoverflow.net/questions/476722

Asked by Will Sawin on MathOverflow: let `X` be a closed Riemann surface constructed by cutting
`2g` holes out of the Riemann sphere and sewing them together in `g` pairs. Twisting the trivial
bundle on the punctured sphere by `(g_1, ..., g_g) ∈ G^g` for a complex reductive group `G` across
the `g` sewings induces a morphism `G^g / G → Bun_G X` (where `G` acts by simultaneous
conjugation). Is this morphism a local isomorphism at every point of `G^g` whose image in
`Bun_G X` is a stable holomorphic principal `G`-bundle?
-/

namespace OMA.S_mo_476722

/-- A connected complex reductive linear algebraic subgroup `G ≤ GL_n(ℂ)`, presented in a faithful
representation closed under conjugate transpose (Cartan-Mostow / Weyl unitary trick). -/
def IsComplexReductiveGroup {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)) : Prop :=
  (∃ (k : ℕ) (P : Fin k → MvPolynomial (Fin n × Fin n) ℂ),
    ∀ g : Matrix.GeneralLinearGroup (Fin n) ℂ,
      g ∈ G ↔ ∀ j : Fin k, MvPolynomial.eval (fun p => g.1 p.1 p.2) (P j) = 0) ∧
  IsConnected (G : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)) ∧
  ∀ g h : Matrix.GeneralLinearGroup (Fin n) ℂ, g ∈ G → h.1 = g.1.conjTranspose → h ∈ G

/-- An algebraic one-parameter subgroup (cocharacter) `λ : ℂˣ →* G`. -/
def IsAlgebraicCocharacter {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (lam : ℂˣ →* Matrix.GeneralLinearGroup (Fin n) ℂ) : Prop :=
  (∀ t : ℂˣ, lam t ∈ G) ∧
  ∀ a b : Fin n, ∃ (N : ℕ) (p : Polynomial ℂ),
    ∀ t : ℂˣ, (lam t).1 a b = ((t : ℂ)⁻¹) ^ N * p.eval (t : ℂ)

/-- A cocharacter `λ : ℂˣ →* G` is noncentral if its image does not centralize all of `G`
(equivalently, defines a proper parabolic subgroup `P(λ) < G`). -/
def IsNoncentralCocharacter {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (lam : ℂˣ →* Matrix.GeneralLinearGroup (Fin n) ℂ) : Prop :=
  ∃ t : ℂˣ, ∃ g ∈ G, lam t * g ≠ g * lam t

/-- Elements of the parabolic subgroup `P(λ) = {g ∈ G | lim_{t → 0} λ(t) g λ(t)⁻¹ exists in G}`. -/
def InParabolic {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (lam : ℂˣ →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∃ g : Matrix.GeneralLinearGroup (Fin n) ℂ, g ∈ G ∧ g.1 = M) ∧
  ∃ l : Matrix.GeneralLinearGroup (Fin n) ℂ, l ∈ G ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℂˣ, ‖(t : ℂ)‖ < δ →
        ∀ a b : Fin n, ‖((lam t).1 * M * (lam t⁻¹).1 - l.1) a b‖ < ε

/-- The Lie algebra `𝔤 = {X ∈ M_n(ℂ) | ∀ t ∈ ℂ, exp(t X) ∈ G}` of `G`. -/
def LieAlgebraSet {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)) :
    Set (Matrix (Fin n) (Fin n) ℂ) :=
  {X | ∀ t : ℂ, ∃ g : Matrix.GeneralLinearGroup (Fin n) ℂ,
    g ∈ G ∧ LinearMap.toContinuousLinearMap (Matrix.toLin' g.1) =
      NormedSpace.exp (t • LinearMap.toContinuousLinearMap (Matrix.toLin' X))}

/-- The parabolic Lie algebra `𝔭(λ) = {X ∈ 𝔤 | lim_{t → 0} Ad(λ(t)) X exists in 𝔤}`. -/
def ParabolicLieSet {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (lam : ℂˣ →* Matrix.GeneralLinearGroup (Fin n) ℂ) :
    Set (Matrix (Fin n) (Fin n) ℂ) :=
  {X | X ∈ LieAlgebraSet G ∧ ∃ Y ∈ LieAlgebraSet G,
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℂˣ, ‖(t : ℂ)‖ < δ →
        ∀ a b : Fin n, ‖((lam t).1 * X * (lam t⁻¹).1 - Y) a b‖ < ε}

/-- Sewing data cutting `2g` disjoint circular holes out of the Riemann sphere `ℂ ∪ {∞}` and
identifying their open annular collars in `g` pairs via orientation-preserving biholomorphisms
reversing inner and outer boundaries, producing a closed Riemann surface of genus `g`. -/
structure SphereSewingData (g : ℕ) where
  centerPos : Fin g → ℂ
  centerNeg : Fin g → ℂ
  innerPos : Fin g → ℝ
  midPos : Fin g → ℝ
  outerPos : Fin g → ℝ
  innerNeg : Fin g → ℝ
  midNeg : Fin g → ℝ
  outerNeg : Fin g → ℝ
  sew : Fin g → ℂ → ℂ
  sewInv : Fin g → ℂ → ℂ
  radii_pos : ∀ i : Fin g, 0 < innerPos i ∧ innerPos i < midPos i ∧ midPos i < outerPos i
  radii_neg : ∀ i : Fin g, 0 < innerNeg i ∧ innerNeg i < midNeg i ∧ midNeg i < outerNeg i
  disj_pos_pos : ∀ i j : Fin g, i ≠ j →
    Disjoint (Metric.closedBall (centerPos i) (outerPos i))
      (Metric.closedBall (centerPos j) (outerPos j))
  disj_neg_neg : ∀ i j : Fin g, i ≠ j →
    Disjoint (Metric.closedBall (centerNeg i) (outerNeg i))
      (Metric.closedBall (centerNeg j) (outerNeg j))
  disj_pos_neg : ∀ i j : Fin g,
    Disjoint (Metric.closedBall (centerPos i) (outerPos i))
      (Metric.closedBall (centerNeg j) (outerNeg j))
  sew_holo : ∀ i : Fin g, DifferentiableOn ℂ (sew i)
    {w : ℂ | innerNeg i < ‖w - centerNeg i‖ ∧ ‖w - centerNeg i‖ < outerNeg i}
  sewInv_holo : ∀ i : Fin g, DifferentiableOn ℂ (sewInv i)
    {z : ℂ | innerPos i < ‖z - centerPos i‖ ∧ ‖z - centerPos i‖ < outerPos i}
  sew_maps : ∀ (i : Fin g) (w : ℂ),
    innerNeg i < ‖w - centerNeg i‖ → ‖w - centerNeg i‖ < outerNeg i →
      innerPos i < ‖sew i w - centerPos i‖ ∧ ‖sew i w - centerPos i‖ < outerPos i ∧
      sewInv i (sew i w) = w
  sewInv_maps : ∀ (i : Fin g) (z : ℂ),
    innerPos i < ‖z - centerPos i‖ → ‖z - centerPos i‖ < outerPos i →
      innerNeg i < ‖sewInv i z - centerNeg i‖ ∧ ‖sewInv i z - centerNeg i‖ < outerNeg i ∧
      sew i (sewInv i z) = z
  sew_inner : ∀ (i : Fin g) (w : ℂ),
    innerNeg i < ‖w - centerNeg i‖ → ‖w - centerNeg i‖ < midNeg i →
      midPos i < ‖sew i w - centerPos i‖
  sew_circle : ∀ (i : Fin g) (w : ℂ),
    ‖w - centerNeg i‖ = midNeg i → ‖sew i w - centerPos i‖ = midPos i
  sew_outer : ∀ (i : Fin g) (w : ℂ),
    midNeg i < ‖w - centerNeg i‖ → ‖w - centerNeg i‖ < outerNeg i →
      ‖sew i w - centerPos i‖ < midPos i

/-- Positive and negative open collar annuli of the `i`-th handle. -/
def SphereSewingData.annPos {g : ℕ} (S : SphereSewingData g) (i : Fin g) : Set ℂ :=
  {z : ℂ | S.innerPos i < ‖z - S.centerPos i‖ ∧ ‖z - S.centerPos i‖ < S.outerPos i}

def SphereSewingData.annNeg {g : ℕ} (S : SphereSewingData g) (i : Fin g) : Set ℂ :=
  {w : ℂ | S.innerNeg i < ‖w - S.centerNeg i‖ ∧ ‖w - S.centerNeg i‖ < S.outerNeg i}

/-- The Riemann sphere with the `2g` closed holes removed. -/
def PuncturedSphere {g : ℕ} (S : SphereSewingData g) : Set (OnePoint ℂ) :=
  {p | ∀ (i : Fin g) (z : ℂ), p = (z : OnePoint ℂ) →
    S.innerPos i < ‖z - S.centerPos i‖ ∧ S.innerNeg i < ‖z - S.centerNeg i‖}

/-- The collar-sewing identification relation on `PuncturedSphere S`. -/
def SewRel {g : ℕ} (S : SphereSewingData g) (p q : PuncturedSphere S) : Prop :=
  p = q ∨
  (∃ (i : Fin g) (w : ℂ), w ∈ S.annNeg i ∧
    p.1 = (w : OnePoint ℂ) ∧ q.1 = (S.sew i w : OnePoint ℂ)) ∨
  (∃ (i : Fin g) (w : ℂ), w ∈ S.annNeg i ∧
    q.1 = (w : OnePoint ℂ) ∧ p.1 = (S.sew i w : OnePoint ℂ))

/-- The closed Riemann surface `X` of genus `g` obtained by sewing `PuncturedSphere S`. -/
abbrev SewnSurface {g : ℕ} (S : SphereSewingData g) : Type :=
  Quot (SewRel S)

/-- Canonical projection from the punctured sphere onto `X`, and chart points on `X`. -/
def sewnProj {g : ℕ} (S : SphereSewingData g) : PuncturedSphere S → SewnSurface S :=
  Quot.mk (SewRel S)

def inftyPt {g : ℕ} (S : SphereSewingData g) : PuncturedSphere S :=
  ⟨OnePoint.infty, fun _ _ h => False.elim (OnePoint.infty_ne_coe _ h)⟩

def sewnInfty {g : ℕ} (S : SphereSewingData g) : SewnSurface S :=
  sewnProj S (inftyPt S)

noncomputable def sewnAt {g : ℕ} (S : SphereSewingData g) (z : ℂ) : SewnSurface S :=
  @dite _ ((z : OnePoint ℂ) ∈ PuncturedSphere S) (Classical.propDecidable _)
    (fun h => sewnProj S ⟨(z : OnePoint ℂ), h⟩) (fun _ => sewnInfty S)

/-- Finite fundamental domain in `ℂ` covering `X \ {∞}` bijectively up to boundary measure zero. -/
def SphereSewingData.fundDomain {g : ℕ} (S : SphereSewingData g) : Set ℂ :=
  {z : ℂ | ∀ i : Fin g, S.midPos i ≤ ‖z - S.centerPos i‖ ∧ S.midNeg i < ‖z - S.centerNeg i‖}

/-- Holomorphic complex-valued functions on an open subset `U ⊆ X`. -/
def IsHolomorphicOnSurface {g : ℕ} (S : SphereSewingData g)
    (U : Set (SewnSurface S)) (f : SewnSurface S → ℂ) : Prop :=
  IsOpen U ∧
  (∀ z : ℂ, (z : OnePoint ℂ) ∈ PuncturedSphere S → sewnAt S z ∈ U →
    ∃ δ : ℝ, 0 < δ ∧ DifferentiableOn ℂ (fun w : ℂ => f (sewnAt S w)) (Metric.ball z δ)) ∧
  (sewnInfty S ∈ U →
    ∃ δ : ℝ, 0 < δ ∧ DifferentiableOn ℂ
      (fun ζ : ℂ => @ite _ (ζ = 0) (Classical.propDecidable _)
        (f (sewnInfty S)) (f (sewnAt S ζ⁻¹))) (Metric.ball 0 δ))

/-- Jointly holomorphic functions on an open subset `W ⊆ B_r(0) × X` (`B_r(0) ⊆ ℂ^m`). -/
def IsHolomorphicOnFamily {g m : ℕ} (S : SphereSewingData g) (r : ℝ)
    (W : Set ((Fin m → ℂ) × SewnSurface S)) (F : (Fin m → ℂ) → SewnSurface S → ℂ) : Prop :=
  IsOpen W ∧
  (∀ (s : Fin m → ℂ) (z : ℂ), ‖s‖ < r →
    (z : OnePoint ℂ) ∈ PuncturedSphere S → (s, sewnAt S z) ∈ W →
    ∃ δ : ℝ, 0 < δ ∧ DifferentiableOn ℂ
      (fun q : (Fin m → ℂ) × ℂ => F q.1 (sewnAt S q.2)) (Metric.ball (s, z) δ)) ∧
  (∀ s : Fin m → ℂ, ‖s‖ < r → (s, sewnInfty S) ∈ W →
    ∃ δ : ℝ, 0 < δ ∧ DifferentiableOn ℂ
      (fun q : (Fin m → ℂ) × ℂ => @ite _ (q.2 = 0) (Classical.propDecidable _)
        (F q.1 (sewnInfty S)) (F q.1 (sewnAt S q.2⁻¹)))
      (Metric.ball (s, (0 : ℂ)) δ))

/-- Holomorphic principal `G`-bundle on `X`, given by an open cover and holomorphic `G`-cocycle. -/
structure PrincipalBundle {g n : ℕ} (S : SphereSewingData g)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)) where
  Idx : Type
  cover : Idx → Set (SewnSurface S)
  trans : Idx → Idx → SewnSurface S → Matrix (Fin n) (Fin n) ℂ
  isOpen_cover : ∀ i : Idx, IsOpen (cover i)
  covers : ∀ x : SewnSurface S, ∃ i : Idx, x ∈ cover i
  holo : ∀ (i j : Idx) (a b : Fin n),
    IsHolomorphicOnSurface S (cover i ∩ cover j) (fun x => trans i j x a b)
  mem_G : ∀ (i j : Idx) (x : SewnSurface S), x ∈ cover i ∩ cover j →
    ∃ h : Matrix.GeneralLinearGroup (Fin n) ℂ, h ∈ G ∧ h.1 = trans i j x
  cocycle_refl : ∀ (i : Idx) (x : SewnSurface S), x ∈ cover i → trans i i x = 1
  cocycle_mul : ∀ (i j k : Idx) (x : SewnSurface S),
    x ∈ cover i ∩ cover j ∩ cover k → trans i j x * trans j k x = trans i k x

/-- Isomorphism of holomorphic principal `G`-bundles on `X`. -/
def PrincipalBundleIso {g n : ℕ} {S : SphereSewingData g}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)}
    (E₁ E₂ : PrincipalBundle S G) : Prop :=
  ∃ gauge : E₁.Idx → E₂.Idx → SewnSurface S → Matrix (Fin n) (Fin n) ℂ,
    (∀ (i : E₁.Idx) (k : E₂.Idx) (a b : Fin n),
      IsHolomorphicOnSurface S (E₁.cover i ∩ E₂.cover k) (fun x => gauge i k x a b)) ∧
    (∀ (i : E₁.Idx) (k : E₂.Idx) (x : SewnSurface S), x ∈ E₁.cover i ∩ E₂.cover k →
      ∃ h : Matrix.GeneralLinearGroup (Fin n) ℂ, h ∈ G ∧ h.1 = gauge i k x) ∧
    (∀ (i j : E₁.Idx) (k l : E₂.Idx) (x : SewnSurface S),
      x ∈ (E₁.cover i ∩ E₁.cover j) ∩ (E₂.cover k ∩ E₂.cover l) →
        gauge i k x * E₂.trans k l x = E₁.trans i j x * gauge j l x)

/-- Lifting a punctured-sphere gauge `triv` into `ℂ`-charts and the `∞`-chart. -/
noncomputable def chartEval {g n : ℕ} {S : SphereSewingData g}
    (f : PuncturedSphere S → Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) (w : ℂ) : ℂ :=
  @dite _ ((w : OnePoint ℂ) ∈ PuncturedSphere S) (Classical.propDecidable _)
    (fun h => f ⟨(w : OnePoint ℂ), h⟩ a b) (fun _ => 0)

noncomputable def inftyChartEval {g n : ℕ} {S : SphereSewingData g}
    (f : PuncturedSphere S → Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) (ζ : ℂ) : ℂ :=
  @ite _ (ζ = 0) (Classical.propDecidable _)
    (f (inftyPt S) a b) (chartEval f a b ζ⁻¹)

/-- `E` is the holomorphic principal `G`-bundle on `X` obtained by trivializing on the punctured
sphere and twisting the `k`-th collar sewing by `γ k ∈ G`. -/
def IsSewnBundle {g n : ℕ} (S : SphereSewingData g)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (γ : Fin g → Matrix.GeneralLinearGroup (Fin n) ℂ)
    (E : PrincipalBundle S G) : Prop :=
  ∃ triv : E.Idx → PuncturedSphere S → Matrix (Fin n) (Fin n) ℂ,
    (∀ (i : E.Idx) (a b : Fin n) (z : ℂ),
      (z : OnePoint ℂ) ∈ PuncturedSphere S → sewnAt S z ∈ E.cover i →
      ∃ δ : ℝ, 0 < δ ∧ DifferentiableOn ℂ (chartEval (triv i) a b) (Metric.ball z δ)) ∧
    (∀ (i : E.Idx) (a b : Fin n), sewnInfty S ∈ E.cover i →
      ∃ δ : ℝ, 0 < δ ∧ DifferentiableOn ℂ (inftyChartEval (triv i) a b) (Metric.ball 0 δ)) ∧
    (∀ (i : E.Idx) (p : PuncturedSphere S), sewnProj S p ∈ E.cover i →
      ∃ h : Matrix.GeneralLinearGroup (Fin n) ℂ, h ∈ G ∧ h.1 = triv i p) ∧
    (∀ (i j : E.Idx) (p : PuncturedSphere S), sewnProj S p ∈ E.cover i ∩ E.cover j →
      E.trans i j (sewnProj S p) * triv j p = triv i p) ∧
    (∀ (i : E.Idx) (k : Fin g) (w : ℂ)
      (hw : (w : OnePoint ℂ) ∈ PuncturedSphere S)
      (hz : (S.sew k w : OnePoint ℂ) ∈ PuncturedSphere S),
      w ∈ S.annNeg k → sewnProj S ⟨(w : OnePoint ℂ), hw⟩ ∈ E.cover i →
        triv i ⟨(S.sew k w : OnePoint ℂ), hz⟩ = triv i ⟨(w : OnePoint ℂ), hw⟩ * (γ k).1)

/-- Holomorphic line bundle on `X`. -/
structure HolomorphicLineBundle {g : ℕ} (S : SphereSewingData g) where
  Idx : Type
  cover : Idx → Set (SewnSurface S)
  trans : Idx → Idx → SewnSurface S → ℂ
  isOpen_cover : ∀ i : Idx, IsOpen (cover i)
  covers : ∀ x : SewnSurface S, ∃ i : Idx, x ∈ cover i
  holo : ∀ i j : Idx, IsHolomorphicOnSurface S (cover i ∩ cover j) (trans i j)
  ne_zero : ∀ (i j : Idx) (x : SewnSurface S), x ∈ cover i ∩ cover j → trans i j x ≠ 0
  cocycle_refl : ∀ (i : Idx) (x : SewnSurface S), x ∈ cover i → trans i i x = 1
  cocycle_mul : ∀ (i j k : Idx) (x : SewnSurface S),
    x ∈ cover i ∩ cover j ∩ cover k → trans i j x * trans j k x = trans i k x

/-- A smooth (`C^∞`) Hermitian metric on a holomorphic line bundle `L` over `X`. -/
def IsSmoothHermitianMetric {g : ℕ} (S : SphereSewingData g) (L : HolomorphicLineBundle S)
    (h : L.Idx → SewnSurface S → ℝ) : Prop :=
  (∀ (i : L.Idx) (x : SewnSurface S), x ∈ L.cover i → 0 < h i x) ∧
  (∀ (i j : L.Idx) (x : SewnSurface S), x ∈ L.cover i ∩ L.cover j →
    h j x = ‖L.trans i j x‖ ^ 2 * h i x) ∧
  (∀ (i : L.Idx) (z : ℂ), (z : OnePoint ℂ) ∈ PuncturedSphere S → sewnAt S z ∈ L.cover i →
    ∃ δ : ℝ, 0 < δ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℂ => h i (sewnAt S w)) (Metric.ball z δ)) ∧
  (∀ i : L.Idx, sewnInfty S ∈ L.cover i →
    ∃ δ : ℝ, 0 < δ ∧ ContDiffOn ℝ (⊤ : ℕ∞)
      (fun ζ : ℂ => @ite _ (ζ = 0) (Classical.propDecidable _)
        (h i (sewnInfty S)) (h i (sewnAt S ζ⁻¹))) (Metric.ball 0 δ))

/-- Planar Laplacian `∂²u/∂x² + ∂²u/∂y²` on `ℂ`. -/
noncomputable def planarLaplacian (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  deriv (fun x : ℝ => deriv (fun x' : ℝ => u ⟨x', z.im⟩) x) z.re +
  deriv (fun y : ℝ => deriv (fun y' : ℝ => u ⟨z.re, y'⟩) y) z.im

/-- First Chern-Weil curvature density `-(1 / 4π) Δ log h` of `(L, h)` in local `ℂ`-coordinates. -/
def IsChernDensity {g : ℕ} (S : SphereSewingData g) (L : HolomorphicLineBundle S)
    (h : L.Idx → SewnSurface S → ℝ) (κ : ℂ → ℝ) : Prop :=
  ∀ (i : L.Idx) (z : ℂ), (z : OnePoint ℂ) ∈ PuncturedSphere S → sewnAt S z ∈ L.cover i →
    κ z = -(1 / (4 * Real.pi)) * planarLaplacian (fun w : ℂ => Real.log (h i (sewnAt S w))) z

/-- `L` is the line bundle `det(E_P ×_P 𝔭(λ))` associated to a parabolic `P(λ)`-bundle `P`. -/
def IsParabolicDetLineBundle {g n : ℕ} (S : SphereSewingData g)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (lam : ℂˣ →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (P : PrincipalBundle S G) (L : HolomorphicLineBundle S) : Prop :=
  ∃ e : P.Idx → L.Idx,
    (∀ i : P.Idx, L.cover (e i) = P.cover i) ∧
    ∀ (i j : P.Idx) (x : SewnSurface S), x ∈ P.cover i ∩ P.cover j →
      ∀ W : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ),
        (W : Set (Matrix (Fin n) (Fin n) ℂ)) = ParabolicLieSet G lam →
        ∀ T : W →ₗ[ℂ] W,
          (∀ ξ : W, (T ξ : Matrix (Fin n) (Fin n) ℂ) = P.trans i j x * ξ.1 * P.trans j i x) →
          L.trans (e i) (e j) x = LinearMap.det T

/-- Ramanathan / Atiyah-Bott stability of a holomorphic principal `G`-bundle `E` on `X`:
for every proper parabolic subgroup `P(λ) < G` (defined by a noncentral cocharacter `λ`) and every
holomorphic reduction `P` of `E` to `P(λ)`, `deg(E_P ×_P 𝔭(λ)) < 0`. -/
def IsStablePrincipalBundle {g n : ℕ} (S : SphereSewingData g)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (E : PrincipalBundle S G) : Prop :=
  ∀ lam : ℂˣ →* Matrix.GeneralLinearGroup (Fin n) ℂ,
    IsAlgebraicCocharacter G lam →
    IsNoncentralCocharacter G lam →
    ∀ P : PrincipalBundle S G,
      (∀ (i j : P.Idx) (x : SewnSurface S), x ∈ P.cover i ∩ P.cover j →
        InParabolic G lam (P.trans i j x)) →
      PrincipalBundleIso P E →
      ∀ (L : HolomorphicLineBundle S) (h : L.Idx → SewnSurface S → ℝ) (κ : ℂ → ℝ),
        IsParabolicDetLineBundle S G lam P L →
        IsSmoothHermitianMetric S L h →
        IsChernDensity S L h κ →
        MeasureTheory.Integrable κ (MeasureTheory.volume.restrict S.fundDomain) ∧
          (∫ z in S.fundDomain, κ z) < 0

/-- Holomorphic family of principal `G`-bundles on `X` parametrized by `{s ∈ ℂ^m | ‖s‖ < r}`. -/
structure PrincipalBundleFamily {g n : ℕ} (S : SphereSewingData g)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)) (m : ℕ) (r : ℝ) where
  Idx : Type
  cover : Idx → Set ((Fin m → ℂ) × SewnSurface S)
  trans : Idx → Idx → (Fin m → ℂ) → SewnSurface S → Matrix (Fin n) (Fin n) ℂ
  r_pos : 0 < r
  isOpen_cover : ∀ i : Idx, IsOpen (cover i)
  covers : ∀ (s : Fin m → ℂ) (x : SewnSurface S), ‖s‖ < r → ∃ i : Idx, (s, x) ∈ cover i
  holo : ∀ (i j : Idx) (a b : Fin n),
    IsHolomorphicOnFamily S r (cover i ∩ cover j) (fun s x => trans i j s x a b)
  mem_G : ∀ (i j : Idx) (s : Fin m → ℂ) (x : SewnSurface S),
    ‖s‖ < r → (s, x) ∈ cover i ∩ cover j →
      ∃ h : Matrix.GeneralLinearGroup (Fin n) ℂ, h ∈ G ∧ h.1 = trans i j s x
  cocycle_refl : ∀ (i : Idx) (s : Fin m → ℂ) (x : SewnSurface S),
    ‖s‖ < r → (s, x) ∈ cover i → trans i i s x = 1
  cocycle_mul : ∀ (i j k : Idx) (s : Fin m → ℂ) (x : SewnSurface S),
    ‖s‖ < r → (s, x) ∈ cover i ∩ cover j ∩ cover k →
      trans i j s x * trans j k s x = trans i k s x

/-- Holomorphic isomorphism over `{‖s‖ < r'}` between a family `F` in `Bun_G X` and the sewn
family pulled back along `γ̃ : {‖s‖ < r'} → G^g`. -/
def IsSewnFamilyPullback {g n m : ℕ} {r : ℝ} (S : SphereSewingData g)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (F : PrincipalBundleFamily S G m r) (r' : ℝ)
    (γt : (Fin m → ℂ) → Fin g → Matrix.GeneralLinearGroup (Fin n) ℂ) : Prop :=
  ∃ triv : F.Idx → (Fin m → ℂ) → PuncturedSphere S → Matrix (Fin n) (Fin n) ℂ,
    (∀ (i : F.Idx) (a b : Fin n) (s : Fin m → ℂ) (z : ℂ), ‖s‖ < r' →
      (z : OnePoint ℂ) ∈ PuncturedSphere S → (s, sewnAt S z) ∈ F.cover i →
      ∃ δ : ℝ, 0 < δ ∧ DifferentiableOn ℂ
        (fun q : (Fin m → ℂ) × ℂ => chartEval (triv i q.1) a b q.2) (Metric.ball (s, z) δ)) ∧
    (∀ (i : F.Idx) (a b : Fin n) (s : Fin m → ℂ), ‖s‖ < r' → (s, sewnInfty S) ∈ F.cover i →
      ∃ δ : ℝ, 0 < δ ∧ DifferentiableOn ℂ
        (fun q : (Fin m → ℂ) × ℂ => inftyChartEval (triv i q.1) a b q.2)
        (Metric.ball (s, (0 : ℂ)) δ)) ∧
    (∀ (i : F.Idx) (s : Fin m → ℂ) (p : PuncturedSphere S),
      ‖s‖ < r' → (s, sewnProj S p) ∈ F.cover i →
        ∃ h : Matrix.GeneralLinearGroup (Fin n) ℂ, h ∈ G ∧ h.1 = triv i s p) ∧
    (∀ (i j : F.Idx) (s : Fin m → ℂ) (p : PuncturedSphere S),
      ‖s‖ < r' → (s, sewnProj S p) ∈ F.cover i ∩ F.cover j →
        F.trans i j s (sewnProj S p) * triv j s p = triv i s p) ∧
    (∀ (i : F.Idx) (s : Fin m → ℂ) (k : Fin g) (w : ℂ)
      (hw : (w : OnePoint ℂ) ∈ PuncturedSphere S)
      (hz : (S.sew k w : OnePoint ℂ) ∈ PuncturedSphere S),
      ‖s‖ < r' → w ∈ S.annNeg k → (s, sewnProj S ⟨(w : OnePoint ℂ), hw⟩) ∈ F.cover i →
        triv i s ⟨(S.sew k w : OnePoint ℂ), hz⟩ = triv i s ⟨(w : OnePoint ℂ), hw⟩ * (γt s k).1)

/-- The central fiber `F|_{s = 0}` of a holomorphic family `F` is isomorphic to `E_γ`. -/
def IsSewnCentralFiber {g n m : ℕ} {r : ℝ} (S : SphereSewingData g)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (F : PrincipalBundleFamily S G m r)
    (γ : Fin g → Matrix.GeneralLinearGroup (Fin n) ℂ) : Prop :=
  ∃ triv₀ : F.Idx → PuncturedSphere S → Matrix (Fin n) (Fin n) ℂ,
    (∀ (i : F.Idx) (a b : Fin n) (z : ℂ), (z : OnePoint ℂ) ∈ PuncturedSphere S →
      ((0 : Fin m → ℂ), sewnAt S z) ∈ F.cover i →
      ∃ δ : ℝ, 0 < δ ∧ DifferentiableOn ℂ (chartEval (triv₀ i) a b) (Metric.ball z δ)) ∧
    (∀ (i : F.Idx) (a b : Fin n), ((0 : Fin m → ℂ), sewnInfty S) ∈ F.cover i →
      ∃ δ : ℝ, 0 < δ ∧ DifferentiableOn ℂ (inftyChartEval (triv₀ i) a b) (Metric.ball 0 δ)) ∧
    (∀ (i : F.Idx) (p : PuncturedSphere S), ((0 : Fin m → ℂ), sewnProj S p) ∈ F.cover i →
      ∃ h : Matrix.GeneralLinearGroup (Fin n) ℂ, h ∈ G ∧ h.1 = triv₀ i p) ∧
    (∀ (i j : F.Idx) (p : PuncturedSphere S),
      ((0 : Fin m → ℂ), sewnProj S p) ∈ F.cover i ∩ F.cover j →
        F.trans i j 0 (sewnProj S p) * triv₀ j p = triv₀ i p) ∧
    (∀ (i : F.Idx) (k : Fin g) (w : ℂ)
      (hw : (w : OnePoint ℂ) ∈ PuncturedSphere S)
      (hz : (S.sew k w : OnePoint ℂ) ∈ PuncturedSphere S),
      w ∈ S.annNeg k → ((0 : Fin m → ℂ), sewnProj S ⟨(w : OnePoint ℂ), hw⟩) ∈ F.cover i →
        triv₀ i ⟨(S.sew k w : OnePoint ℂ), hz⟩ = triv₀ i ⟨(w : OnePoint ℂ), hw⟩ * (γ k).1)

/-- The sewing morphism `G^g / G → Bun_G X` is a complex-analytic local isomorphism at `γ ∈ G^g`:
locally around `γ`, sewn-bundle isomorphism coincides with simultaneous `G`-conjugation, and every
holomorphic family of principal `G`-bundles on `X` through `E_γ` lifts locally around `0` to a
holomorphic map into `G^g` passing through the `G`-orbit of `γ`. -/
def IsLocalIsoToBunGAt {g n : ℕ} (S : SphereSewingData g)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (γ : Fin g → Matrix.GeneralLinearGroup (Fin n) ℂ) : Prop :=
  (∃ δ : ℝ, 0 < δ ∧
    ∀ (γ₁ γ₂ : Fin g → Matrix.GeneralLinearGroup (Fin n) ℂ)
      (E₁ E₂ : PrincipalBundle S G),
      (∀ k : Fin g, γ₁ k ∈ G ∧ ∀ a b : Fin n, ‖(γ₁ k).1 a b - (γ k).1 a b‖ < δ) →
      (∀ k : Fin g, γ₂ k ∈ G ∧ ∀ a b : Fin n, ‖(γ₂ k).1 a b - (γ k).1 a b‖ < δ) →
      IsSewnBundle S G γ₁ E₁ → IsSewnBundle S G γ₂ E₂ → PrincipalBundleIso E₁ E₂ →
      ∃ h ∈ G, ∀ k : Fin g, γ₂ k = h * γ₁ k * h⁻¹) ∧
  (∀ (m : ℕ) (r : ℝ) (F : PrincipalBundleFamily S G m r),
    IsSewnCentralFiber S G F γ →
    ∃ (r' : ℝ) (γt : (Fin m → ℂ) → Fin g → Matrix.GeneralLinearGroup (Fin n) ℂ),
      0 < r' ∧ r' ≤ r ∧
      (∀ (s : Fin m → ℂ) (k : Fin g), ‖s‖ < r' → γt s k ∈ G) ∧
      (∀ (k : Fin g) (a b : Fin n),
        DifferentiableOn ℂ (fun s : Fin m → ℂ => (γt s k).1 a b) (Metric.ball 0 r')) ∧
      (∃ h ∈ G, ∀ k : Fin g, γt 0 k = h * γ k * h⁻¹) ∧
      IsSewnFamilyPullback S G F r' γt)

/-- Is the sewing morphism `G^g / G → Bun_G X` a local isomorphism at every tuple `γ ∈ G^g` whose
induced sewn holomorphic principal `G`-bundle on `X` is stable? -/
theorem main :
    ∀ (g : ℕ) (S : SphereSewingData g) (n : ℕ)
      (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)),
      IsComplexReductiveGroup G →
      ∀ (γ : Fin g → Matrix.GeneralLinearGroup (Fin n) ℂ) (E : PrincipalBundle S G),
        (∀ k : Fin g, γ k ∈ G) →
        IsSewnBundle S G γ E →
        IsStablePrincipalBundle S G E →
        IsLocalIsoToBunGAt S G γ := by
  sorry

end OMA.S_mo_476722
