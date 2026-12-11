import Mathlib

/-!
# MathOverflow 336143 — Weak vs. strong `L^p` curvature convergence under Cheeger–Gromov bounds

Given a sequence of compact smooth `n`-dimensional Riemannian manifolds `(M_i, g_i)` with
uniformly bounded `|sec| ≤ K₀`, uniformly bounded diameter `diam ≤ D₀`, and uniformly bounded
volume `vol ≥ V₀ > 0`, the Cheeger–Gromov / Peters / Greene–Wu / Anderson compactness theorem
gives a subsequence converging weakly in `W^{2, p}` (and strongly in `C^{1, α}`) to a compact
limit Riemannian manifold `(M, g)`.

MO 336143 asks whether the weak `L^p` convergence of the Riemann curvature tensor of `f_j^* g_{i_j}`
to that of `g` is genuinely necessary, or whether it can be upgraded to strong `L^p` convergence.

We state the conjectured strong-convergence upgrade in `main` in a weakened form: the limit metric
`g` is only required to be `C^1` (matching Cheeger–Gromov / Peters `C^{1, α} ∩ W^{2, p}` regularity,
never forcing `C^∞`), `f_j^* g_{i_j} → g` locally in `C^1`, and for some `p ≥ 1` the Riemann
curvature tensor of `f_j^* g_{i_j}` converges strongly in `L^p_loc` to some locally `L^p` tensor
field `R`. Refuting this immediately refutes strong `L^p` curvature convergence for every `p ≥ 1`
(in particular against the distributional curvature of `g`, as well as Cauchyness in `L^p_loc` and
strong `W^{2, p}` convergence).
-/

namespace OMA.S_mo_336143

/-- Standard `n`-dimensional real coordinate space `ℝ^n`. -/
abbrev Rn (n : ℕ) : Type := Fin n → ℝ

/-- Partial derivative `∂_a f(x)` of a scalar function on `ℝ^n`. -/
noncomputable def pderivR {n : ℕ} (f : Rn n → ℝ) (x : Rn n) (a : Fin n) : ℝ :=
  fderiv ℝ f x (Pi.single a 1)

/-- Bilinear pairing `uᵀ A v` associated to an `n × n` real matrix `A`. -/
def quadForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u v : Rn n) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, A a b * u a * v b

/-- A smooth Riemannian metric on a smooth `n`-manifold `M`, given in every chart by a smooth
symmetric positive-definite matrix transforming by pullback along chart transitions. -/
structure RiemannianMetric (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Rn n) M] : Type where
  val : OpenPartialHomeomorph M (Rn n) → Rn n → Matrix (Fin n) (Fin n) ℝ
  smooth : ∀ e ∈ atlas (Rn n) M, ∀ a b : Fin n,
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => val e x a b) e.target
  symm : ∀ e ∈ atlas (Rn n) M, ∀ x ∈ e.target, (val e x).IsSymm
  posDef : ∀ e ∈ atlas (Rn n) M, ∀ x ∈ e.target, ∀ v : Rn n, v ≠ 0 →
    0 < quadForm (val e x) v v
  compat : ∀ e₁ ∈ atlas (Rn n) M, ∀ e₂ ∈ atlas (Rn n) M,
    ∀ x ∈ e₁.target ∩ e₁.symm ⁻¹' e₂.source, ∀ u v : Rn n,
      quadForm (val e₁ x) u v =
        quadForm (val e₂ (e₂ (e₁.symm x)))
          (fderiv ℝ (e₂ ∘ e₁.symm) x u) (fderiv ℝ (e₂ ∘ e₁.symm) x v)

/-- A `C^1` Riemannian metric on a smooth `n`-manifold `M`, given in every chart by a `C^1`
symmetric positive-definite matrix transforming by pullback along chart transitions. -/
structure LimitMetricC1 (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Rn n) M] : Type where
  val : OpenPartialHomeomorph M (Rn n) → Rn n → Matrix (Fin n) (Fin n) ℝ
  c1 : ∀ e ∈ atlas (Rn n) M, ∀ a b : Fin n,
    ContDiffOn ℝ 1 (fun x => val e x a b) e.target
  symm : ∀ e ∈ atlas (Rn n) M, ∀ x ∈ e.target, (val e x).IsSymm
  posDef : ∀ e ∈ atlas (Rn n) M, ∀ x ∈ e.target, ∀ v : Rn n, v ≠ 0 →
    0 < quadForm (val e x) v v
  compat : ∀ e₁ ∈ atlas (Rn n) M, ∀ e₂ ∈ atlas (Rn n) M,
    ∀ x ∈ e₁.target ∩ e₁.symm ⁻¹' e₂.source, ∀ u v : Rn n,
      quadForm (val e₁ x) u v =
        quadForm (val e₂ (e₂ (e₁.symm x)))
          (fderiv ℝ (e₂ ∘ e₁.symm) x u) (fderiv ℝ (e₂ ∘ e₁.symm) x v)

/-- Christoffel symbols `Γ_{ab}^c(x)` of a local metric tensor `G`. -/
noncomputable def christoffel {n : ℕ} (G : Rn n → Matrix (Fin n) (Fin n) ℝ)
    (x : Rn n) (a b c : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ d : Fin n, (G x)⁻¹ c d *
    (pderivR (fun y => G y b d) x a + pderivR (fun y => G y a d) x b -
     pderivR (fun y => G y a b) x d)

/-- `(1, 3)`-Riemann curvature tensor `R_{abc}^d(x)` of a local metric tensor `G`. -/
noncomputable def riemannUp {n : ℕ} (G : Rn n → Matrix (Fin n) (Fin n) ℝ)
    (x : Rn n) (a b c d : Fin n) : ℝ :=
  pderivR (fun y => christoffel G y b c d) x a -
  pderivR (fun y => christoffel G y a c d) x b +
  (∑ e : Fin n, christoffel G x a e d * christoffel G x b c e) -
  (∑ e : Fin n, christoffel G x b e d * christoffel G x a c e)

/-- `(0, 4)`-Riemann curvature tensor `R_{abcd}(x) = ∑_e G_{de}(x) R_{abc}^e(x)`. -/
noncomputable def riemannDown {n : ℕ} (G : Rn n → Matrix (Fin n) (Fin n) ℝ)
    (x : Rn n) (a b c d : Fin n) : ℝ :=
  ∑ e : Fin n, G x d e * riemannUp G x a b c e

/-- Sectional curvature `sec_G(x; u, v)` of the 2-plane spanned by `u, v` at `x`. -/
noncomputable def secCurv {n : ℕ} (G : Rn n → Matrix (Fin n) (Fin n) ℝ)
    (x u v : Rn n) : ℝ :=
  -(∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      riemannDown G x a b c d * u a * v b * u c * v d) /
    (quadForm (G x) u u * quadForm (G x) v v - (quadForm (G x) u v) ^ 2)

/-- Uniform bilateral sectional curvature bound `|sec_g| ≤ K₀` on `(M, g)`. -/
def HasBoundedSecCurv (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Rn n) M]
    (g : RiemannianMetric n M) (K₀ : ℝ) : Prop :=
  ∀ e ∈ atlas (Rn n) M, ∀ x ∈ e.target, ∀ u v : Rn n,
    0 < quadForm (g.val e x) u u * quadForm (g.val e x) v v - (quadForm (g.val e x) u v) ^ 2 →
      |secCurv (g.val e) x u v| ≤ K₀

/-- Riemannian length on `[0, 1]` of a smooth curve `γ : ℝ → M`. -/
noncomputable def curveLength (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Rn n) M]
    (g : RiemannianMetric n M) (γ : ℝ → M) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    Real.sqrt
      (quadForm
        (g.val (chartAt (Rn n) (γ t)) (chartAt (Rn n) (γ t) (γ t)))
        (deriv (chartAt (Rn n) (γ t) ∘ γ) t)
        (deriv (chartAt (Rn n) (γ t) ∘ γ) t))

/-- Upper bound `D₀` on the Riemannian diameter of `(M, g)`: any two points are joined by a
smooth curve of length at most `D₀`. -/
def HasBoundedDiameter (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Rn n) M]
    (g : RiemannianMetric n M) (D₀ : ℝ) : Prop :=
  ∀ p q : M, ∃ γ : ℝ → M,
    ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ (Rn n)) (⊤ : ℕ∞) γ ∧
    γ 0 = p ∧ γ 1 = q ∧ curveLength n M g γ ≤ D₀

/-- Lower bound `V₀` on the Riemannian volume of `(M, g)`: there exist finitely many measurable
chart subsets with pairwise disjoint images in `M` whose total Riemannian volume is at least
`V₀`. -/
def HasVolumeLowerBound (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Rn n) M]
    (g : RiemannianMetric n M) (V₀ : ℝ) : Prop :=
  ∃ (k : ℕ) (e : Fin k → OpenPartialHomeomorph M (Rn n)) (S : Fin k → Set (Rn n)),
    (∀ i, e i ∈ atlas (Rn n) M) ∧
    (∀ i, S i ⊆ (e i).target) ∧
    (∀ i, MeasurableSet (S i)) ∧
    Pairwise (fun i j => Disjoint ((e i).symm '' S i) ((e j).symm '' S j)) ∧
    V₀ ≤ ∑ i : Fin k, ∫ x in S i, Real.sqrt (g.val (e i) x).det

/-- A smooth diffeomorphism between smooth `n`-manifolds `M` and `N`. -/
structure SmoothDiffeo (n : ℕ) (M N : Type)
    [TopologicalSpace M] [ChartedSpace (Rn n) M]
    [TopologicalSpace N] [ChartedSpace (Rn n) N] : Type where
  toEquiv : M ≃ N
  smooth_toFun :
    ContMDiff (modelWithCornersSelf ℝ (Rn n)) (modelWithCornersSelf ℝ (Rn n)) (⊤ : ℕ∞) toEquiv
  smooth_invFun :
    ContMDiff (modelWithCornersSelf ℝ (Rn n)) (modelWithCornersSelf ℝ (Rn n)) (⊤ : ℕ∞)
      toEquiv.symm

/-- Local matrix representation of the pullback metric `f^* h` in a chart `e` of `M`. -/
noncomputable def pullbackMetricVal {n : ℕ} {M N : Type}
    [TopologicalSpace M] [ChartedSpace (Rn n) M]
    [TopologicalSpace N] [ChartedSpace (Rn n) N]
    (f : SmoothDiffeo n M N) (h : RiemannianMetric n N)
    (e : OpenPartialHomeomorph M (Rn n)) (x : Rn n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b =>
    quadForm
      (h.val (chartAt (Rn n) (f.toEquiv (e.symm x)))
        (chartAt (Rn n) (f.toEquiv (e.symm x)) (f.toEquiv (e.symm x))))
      (fderiv ℝ (chartAt (Rn n) (f.toEquiv (e.symm x)) ∘ f.toEquiv ∘ e.symm) x (Pi.single a 1))
      (fderiv ℝ (chartAt (Rn n) (f.toEquiv (e.symm x)) ∘ f.toEquiv ∘ e.symm) x (Pi.single b 1))

/-- Local `C^1` convergence of a sequence of metric tensors `H j` to a `C^1` limit metric `g` on
compact chart subsets of `M`. -/
def MetricConvergesC1 (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Rn n) M]
    (H : ℕ → OpenPartialHomeomorph M (Rn n) → Rn n → Matrix (Fin n) (Fin n) ℝ)
    (g : LimitMetricC1 n M) : Prop :=
  ∀ e ∈ atlas (Rn n) M, ∀ K : Set (Rn n), IsCompact K → K ⊆ e.target →
    ∀ a b : Fin n,
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j ≥ N, ∀ x ∈ K,
        |H j e x a b - g.val e x a b| < ε) ∧
      (∀ c : Fin n, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j ≥ N, ∀ x ∈ K,
        |pderivR (fun y => H j e y a b) x c - pderivR (fun y => g.val e y a b) x c| < ε)

/-- Strong `L^p` convergence of the Riemann curvature tensor of `H j` to a locally `L^p`
`(1, 3)`-tensor field `R` on compact chart subsets of `M`. -/
def CurvatureConvergesStrongLp (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Rn n) M]
    (H : ℕ → OpenPartialHomeomorph M (Rn n) → Rn n → Matrix (Fin n) (Fin n) ℝ)
    (R : OpenPartialHomeomorph M (Rn n) → Rn n → Fin n → Fin n → Fin n → Fin n → ℝ)
    (p : ℝ) : Prop :=
  ∀ e ∈ atlas (Rn n) M, ∀ K : Set (Rn n), IsCompact K → K ⊆ e.target →
    ∀ a b c d : Fin n,
      MeasureTheory.MemLp (fun x => R e x a b c d) (ENNReal.ofReal p)
        (MeasureTheory.volume.restrict K) ∧
      Filter.Tendsto
        (fun j => ∫ x in K,
          |riemannUp (H j e) x a b c d - R e x a b c d| ^ p)
        Filter.atTop (nhds 0)

/-- Conjectured strong `L^p` curvature convergence upgrade of the Cheeger–Gromov / Peters /
Greene–Wu / Anderson compactness theorem (MO 336143). -/
theorem main :
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (Mseq : ℕ → Type)
      [∀ i, TopologicalSpace (Mseq i)] [∀ i, T2Space (Mseq i)]
      [∀ i, CompactSpace (Mseq i)] [∀ i, ConnectedSpace (Mseq i)]
      [∀ i, ChartedSpace (Rn n) (Mseq i)]
      [∀ i, IsManifold (modelWithCornersSelf ℝ (Rn n)) (⊤ : ℕ∞) (Mseq i)]
      (gseq : ∀ i, RiemannianMetric n (Mseq i))
      (K₀ D₀ V₀ : ℝ), 0 < K₀ → 0 < D₀ → 0 < V₀ →
      (∀ i, HasBoundedSecCurv n (Mseq i) (gseq i) K₀) →
      (∀ i, HasBoundedDiameter n (Mseq i) (gseq i) D₀) →
      (∀ i, HasVolumeLowerBound n (Mseq i) (gseq i) V₀) →
      ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
        (_ : CompactSpace M) (_ : ConnectedSpace M)
        (_ : ChartedSpace (Rn n) M)
        (_ : IsManifold (modelWithCornersSelf ℝ (Rn n)) (⊤ : ℕ∞) M)
        (g : LimitMetricC1 n M)
        (sub : ℕ → ℕ) (f : ∀ j, SmoothDiffeo n M (Mseq (sub j))),
        StrictMono sub ∧
        MetricConvergesC1 n M (fun j => pullbackMetricVal (f j) (gseq (sub j))) g ∧
        ∃ (p : ℝ)
          (R : OpenPartialHomeomorph M (Rn n) → Rn n → Fin n → Fin n → Fin n → Fin n → ℝ),
          1 ≤ p ∧
          CurvatureConvergesStrongLp n M
            (fun j => pullbackMetricVal (f j) (gseq (sub j))) R p := by
  sorry

end OMA.S_mo_336143
