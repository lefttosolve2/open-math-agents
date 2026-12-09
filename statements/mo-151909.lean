import Mathlib

/-!
# Szegő projection on higher-codimension CR manifolds

Formalizes the affirmative claim of MathOverflow question 151909:
for every compact, connected, smooth, generic, Levi-generating CR submanifold `M ⊂ ℂ^N`
of real codimension `k > 1` (with positive CR dimension `N - k ≥ 1`), equipped with its
induced Euclidean Riemannian surface measure `σ`, the Szegő projection
`S : L²(M, σ) → H²(M, σ)` onto the closed Hardy space of distributional CR functions
(`∂̄_b f = 0` in the sense of distributions) is an integral operator (represented off the
diagonal by an integral kernel `K : M × M → ℂ`).
-/

namespace OMA.S_mo_151909

open MeasureTheory

/-- The zero locus `M_ρ = {z ∈ ℂ^N | ρ(z) = 0}` of a defining map `ρ : ℂ^N → ℝ^k`. -/
def submanifold {N k : ℕ} (ρ : (Fin N → ℂ) → (Fin k → ℝ)) : Set (Fin N → ℂ) :=
  {z | ρ z = 0}

/-- Real tangent vector to `M_ρ` at `p`: `dρ_p(v) = 0`. -/
def IsTangent {N k : ℕ} (ρ : (Fin N → ℂ) → (Fin k → ℝ))
    (p v : Fin N → ℂ) : Prop :=
  fderiv ℝ ρ p v = 0

/-- Holomorphic (CR) tangent vector to `M_ρ` at `p`: `v ∈ T_p M_ρ ∩ i T_p M_ρ`. -/
def IsCRTangent {N k : ℕ} (ρ : (Fin N → ℂ) → (Fin k → ℝ))
    (p v : Fin N → ℂ) : Prop :=
  IsTangent ρ p v ∧ IsTangent ρ p (Complex.I • v)

/-- Smooth ambient vector field whose values along `M_ρ` lie in the CR tangent bundle. -/
def IsSmoothCRField {N k : ℕ} (ρ : (Fin N → ℂ) → (Fin k → ℝ))
    (V : (Fin N → ℂ) → (Fin N → ℂ)) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) V ∧ ∀ p ∈ submanifold ρ, IsCRTangent ρ p (V p)

/-- Lie bracket `[X, Y]_p = dY_p(X(p)) - dX_p(Y(p))` of ambient vector fields. -/
noncomputable def lieBracket {N : ℕ}
    (X Y : (Fin N → ℂ) → (Fin N → ℂ)) (p : Fin N → ℂ) : Fin N → ℂ :=
  fderiv ℝ Y p (X p) - fderiv ℝ X p (Y p)

/-- Levi-generating (finite type 2 / minimal) CR condition: at every `p ∈ M_ρ`, the CR
tangent space together with first-order Levi brackets `[V, iV]_p` spans `T_p M_ρ`. -/
def IsLeviGenerating {N k : ℕ} (ρ : (Fin N → ℂ) → (Fin k → ℝ)) : Prop :=
  ∀ p ∈ submanifold ρ, ∀ w : Fin N → ℂ, IsTangent ρ p w →
    ∃ (h : Fin N → ℂ) (m : ℕ) (c : Fin m → ℝ)
      (V : Fin m → (Fin N → ℂ) → (Fin N → ℂ)),
      IsCRTangent ρ p h ∧
      (∀ j, IsSmoothCRField ρ (V j)) ∧
      w = h + ∑ j : Fin m, c j • lieBracket (V j) (fun z => Complex.I • V j z) p

/-- A smooth defining map `ρ : ℂ^N → ℝ^k` whose zero locus `M_ρ` is a nonempty, compact,
connected, generic, Levi-generating smooth CR submanifold of real codimension `k`. -/
def IsCompactGenericLeviCR {N k : ℕ} (ρ : (Fin N → ℂ) → (Fin k → ℝ)) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ρ ∧
  (submanifold ρ).Nonempty ∧
  IsCompact (submanifold ρ) ∧
  IsConnected (submanifold ρ) ∧
  (∀ p ∈ submanifold ρ, Function.Surjective (fderiv ℝ ρ p)) ∧
  (∀ p ∈ submanifold ρ, ∀ w : Fin N → ℂ,
    ∃ u v : Fin N → ℂ, IsTangent ρ p u ∧ IsTangent ρ p v ∧ w = u + Complex.I • v) ∧
  IsLeviGenerating ρ

/-- Standard real Euclidean inner product on `ℂ^N`. -/
def realInner {N : ℕ} (u v : Fin N → ℂ) : ℝ :=
  ∑ j : Fin N, ((u j).re * (v j).re + (u j).im * (v j).im)

/-- Induced Riemannian Gram matrix `(⟨∂_i Φ(x), ∂_j Φ(x)⟩_ℝ)_{i, j}` of a map
`Φ : ℝ^d → ℂ^N` at `x`. -/
noncomputable def gramMatrix {N d : ℕ} (Φ : (Fin d → ℝ) → (Fin N → ℂ))
    (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j =>
    realInner (fderiv ℝ Φ x (Pi.single i 1)) (fderiv ℝ Φ x (Pi.single j 1))

/-- `σ` is the induced Euclidean Riemannian surface measure on `M_ρ`: a finite Borel
measure that on every smooth local parametrization `Φ : U → M_ρ` (from an open set
`U ⊆ ℝ^(2N - k)` with injective differential) pushes forward `√(det G_Φ(u)) du`. -/
def IsEuclideanSurfaceMeasure {N k : ℕ} (ρ : (Fin N → ℂ) → (Fin k → ℝ))
    (σ : Measure (submanifold ρ)) : Prop :=
  IsFiniteMeasure σ ∧
  ∀ (U : Set (Fin (2 * N - k) → ℝ)) (Φ : (Fin (2 * N - k) → ℝ) → (Fin N → ℂ)),
    IsOpen U → ContDiffOn ℝ (⊤ : ℕ∞) Φ U → Set.InjOn Φ U →
    (∀ u ∈ U, Φ u ∈ submanifold ρ) →
    (∀ u ∈ U, Function.Injective (fderiv ℝ Φ u)) →
    ∀ E : Set (Fin (2 * N - k) → ℝ), MeasurableSet E → E ⊆ U →
      σ ((Subtype.val : submanifold ρ → Fin N → ℂ) ⁻¹' (Φ '' E)) =
        ∫⁻ u in E, ENNReal.ofReal (Real.sqrt (gramMatrix Φ u).det) ∂volume

/-- Tangential `(0, 1)`-directional derivative
`L̄_V φ(p) = (1/2) (dφ_p(V(p)) + i dφ_p(i V(p)))` along a CR vector field `V`. -/
noncomputable def dbarDeriv {N : ℕ} (V : (Fin N → ℂ) → (Fin N → ℂ))
    (φ : (Fin N → ℂ) → ℂ) (p : Fin N → ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ φ p (V p) + Complex.I * fderiv ℝ φ p (Complex.I • V p))

/-- Distributional CR condition `∂̄_b f = 0` on `M_ρ`: `f ∈ L²(M_ρ, σ)` vanishes against
every formal adjoint `ψ*` of `L̄_V` on smooth test functions `ψ`. -/
def IsDistributionalCR {N k : ℕ} (ρ : (Fin N → ℂ) → (Fin k → ℝ))
    (σ : Measure (submanifold ρ)) (f : Lp ℂ 2 σ) : Prop :=
  ∀ V : (Fin N → ℂ) → (Fin N → ℂ), IsSmoothCRField ρ V →
    ∀ ψ ψStar : (Fin N → ℂ) → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → ContDiff ℝ (⊤ : ℕ∞) ψStar →
      (∀ φ : (Fin N → ℂ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ →
        ∫ p : submanifold ρ, dbarDeriv V φ p.1 * ψ p.1 ∂σ =
        ∫ p : submanifold ρ, φ p.1 * ψStar p.1 ∂σ) →
      ∫ p : submanifold ρ, (f : submanifold ρ → ℂ) p * ψStar p.1 ∂σ = 0

/-- `S : L²(M_ρ, σ) → L²(M_ρ, σ)` is the Szegő projection: the orthogonal projection
onto the Hardy space `H²(M_ρ) = {h ∈ L²(M_ρ, σ) | ∂̄_b h = 0}`. -/
def IsSzegoProjection {N k : ℕ} (ρ : (Fin N → ℂ) → (Fin k → ℝ))
    (σ : Measure (submanifold ρ)) (S : Lp ℂ 2 σ →L[ℂ] Lp ℂ 2 σ) : Prop :=
  (∀ f : Lp ℂ 2 σ, IsDistributionalCR ρ σ (S f)) ∧
  (∀ f h : Lp ℂ 2 σ, IsDistributionalCR ρ σ h → @inner ℂ _ _ (f - S f) h = 0)

/-- `S` is an integral operator (at least off the diagonal): there exists a kernel
`K : M_ρ × M_ρ → ℂ` such that for every smooth function `F` and every open `U ⊆ M_ρ`
disjoint from `tsupport (F|_{M_ρ})`, `(S F)(x) = ∫_M K(x, y) F(y) dσ(y)` for `σ`-a.e.
`x ∈ U`. (Any global measurable-kernel integral operator on `L²(M_ρ, σ)` and any
singular integral operator with a smooth/continuous/locally-integrable off-diagonal
kernel satisfies this property.) -/
def IsOffDiagonalIntegralOp {N k : ℕ} {ρ : (Fin N → ℂ) → (Fin k → ℝ)}
    (σ : Measure (submanifold ρ)) (S : Lp ℂ 2 σ →L[ℂ] Lp ℂ 2 σ) : Prop :=
  ∃ K : submanifold ρ → submanifold ρ → ℂ,
    ∀ F : (Fin N → ℂ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) F →
      ∀ fLp : Lp ℂ 2 σ, (∀ᵐ p ∂σ, (fLp : submanifold ρ → ℂ) p = F p.1) →
      ∀ U : Set (submanifold ρ), IsOpen U →
        Disjoint U (tsupport (fun p : submanifold ρ => F p.1)) →
        ∀ᵐ x ∂(σ.restrict U),
          Integrable (fun y : submanifold ρ => K x y * F y.1) σ ∧
          (S fLp : submanifold ρ → ℂ) x = ∫ y : submanifold ρ, K x y * F y.1 ∂σ

/-- Affirmative claim of MO 151909: the Szegő projection on every compact, connected,
smooth, generic, Levi-generating CR submanifold `M ⊂ ℂ^N` of real codimension `k > 1`
(with positive CR dimension `N - k ≥ 1`) is an integral operator. -/
theorem main :
    ∀ (N k : ℕ), 1 < k → k < N →
    ∀ (ρ : (Fin N → ℂ) → (Fin k → ℝ)),
      IsCompactGenericLeviCR ρ →
    ∀ (σ : Measure (submanifold ρ)),
      IsEuclideanSurfaceMeasure ρ σ →
    ∀ (S : Lp ℂ 2 σ →L[ℂ] Lp ℂ 2 σ),
      IsSzegoProjection ρ σ S →
      IsOffDiagonalIntegralOp σ S := by
  sorry

end OMA.S_mo_151909
