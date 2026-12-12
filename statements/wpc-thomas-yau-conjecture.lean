import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Thomas–Yau conjecture

Source: https://en.wikipedia.org/wiki/Thomas%E2%80%93Yau_conjecture
Credit: @theopavlove

The conjecture, in the form the source states it as Thomas–Yau's:

> If an oriented, graded, almost-calibrated Lagrangian `L` is stable, then the Lagrangian mean
> curvature flow exists for all time and converges to a special Lagrangian representative in the
> Hamiltonian isotopy class `[L]`.

The notions of the source that are formalised here, in its own terms:

* A Calabi–Yau manifold `(X, ω, Ω)` of complex dimension `n`: a real `2n`-manifold with a symplectic
  form `ω`, a Calabi–Yau (Ricci-flat Kähler) metric `g`, the compatible complex structure `J`, and a
  holomorphic volume form `Ω` of pointwise norm one. The metric `g` is a field of `CalabiYau`, and
  the chart formula for its Christoffel symbols is what the mean curvature below is computed from.
* A Lagrangian submanifold: a real `n`-dimensional submanifold `L ⊆ X` with `ω|_L = 0`
  (`LagrangianEmbedding`).
* An orientation of `L` is a nowhere-vanishing alternating `n`-form `d V_L` (`vol`), i.e. a volume
  form; `Ω|_L = f d V_L` with `‖f‖ = 1`, and the phase angle is `f = e^{i ϑ}`. A grading is a
  continuous lift `ϑ : L → ℝ` of the phase angle (`GradedLagrangian`, field `phase`), and a special
  Lagrangian is an oriented graded Lagrangian whose phase is constant (`IsSpecialLagrangian`).
* Almost calibrated: the lifted phase lies in `(-π/2, π/2)` up to an integer shift of the interval
  (`IsAlmostCalibrated`), as on the source page.
* The Lagrangian mean curvature flow starting at `L`: a smooth one-parameter family `F` of
  Lagrangian embeddings with `F 0 = L` whose velocity is the mean curvature vector of the
  Lagrangian, `d F_t / d t = H_{F_t}` (`IsLagrangianMCF`). The mean curvature vector is computed
  from the second fundamental form of the parametrised submanifold with respect to the Calabi–Yau
  metric, in the chart of `X` around the point, from the Christoffel symbols of `g`
  (`meanCurvatureCoord`), which is an intrinsic (chart-independent) vector.
* The Hamiltonian isotopy class `[L]`: two Lagrangian embeddings are Hamiltonian isotopic when one
  can be carried to the other by a smooth family of Lagrangian embeddings whose velocities are all
  Hamiltonian vector fields (`HamiltonianIsotopic`). Lagrangian mean curvature flow preserves this
  class, which is why the limit below is required to lie in `[L]`.
* Converges: the family converges to the limit embedding pointwise (`ConvergesTo`).

What the source itself leaves imprecise, and how it is carried here (documented predicate fields,
the pattern used throughout this catalogue where Mathlib has no API):

* The Calabi–Yau condition on `(g, ω, J, Ω)` — `J` integrable and `g` Ricci flat, equivalently `Ω`
  parallel — is the field `calabiYau : Prop` of `CalabiYau`; Mathlib at this pin has no integrability,
  curvature or Levi-Civita connection API. The algebraic conditions (`J² = -1`, `ω = g(J·,·)`,
  symmetry and positivity of `g`, non-degeneracy of `ω`, closedness of `ω`, `Ω` alternating of type
  `(n,0)` and of norm one) are stated concretely.
* Thomas's stability condition — when `(L, ϑ)` splits as a graded Lagrangian connected sum
  `(L₁, ϑ₁) # (L₂, ϑ₂)` of almost-calibrated Lagrangians, the average phases satisfy `θ₁ < θ₂` —
  is the field `stable : Prop` of `StableGradedLagrangian`; Mathlib has neither Lagrangian surgery
  nor a Fukaya category. The source notes the same imprecision: the particular stability condition
  is not yet known.

The source does not fix the stability condition (its own words: the statement is not completely
precise, as the particular stability condition is not yet known), so it enters `main` as the
hypothesis parameter `isThomasYauStable` of `StableGradedLagrangian`, carrying the definition quoted
in its docstring. Everything else in `main` is a concrete statement about `X`, `ω`, `g`, `Ω` and
Lagrangian embeddings.

Nothing about the conjecture is asserted beyond the statement of `main`; the body of `main` is the
only `sorry` in this file.
-/

namespace OMA.S_wpc_thomas_yau_conjecture

open scoped Manifold ContDiff

/-- The model space `ℝ^k`, the target of every chart used below. -/
abbrev Model (k : ℕ) : Type := EuclideanSpace ℝ (Fin k)

/-- The `i`-th vector of the standard basis of the model space. -/
noncomputable def basisVec {k : ℕ} (i : Fin k) : Model k := EuclideanSpace.single i (1 : ℝ)

/-- The derivative of a scalar function on the model space in the direction of `basisVec i`. -/
noncomputable def partDeriv {k : ℕ} (φ : Model k → ℝ) (i : Fin k) (y : Model k) : ℝ :=
  fderiv ℝ φ y (basisVec i)

section Ambient

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Model (2 * n)) X]
  [IsManifold (𝓡 (2 * n)) ∞ X]

/-- A Riemannian metric tensor field on `X`: a symmetric positive definite family of inner products
on the tangent spaces. -/
abbrev MetricField (n : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace (Model (2 * n)) X]
    [IsManifold (𝓡 (2 * n)) ∞ X] :=
  (x : X) → TangentSpace (𝓡 (2 * n)) x →L[ℝ] TangentSpace (𝓡 (2 * n)) x →L[ℝ] ℝ

/-- A complex-valued alternating `n`-form field on `X` (the holomorphic volume form `Ω`). -/
abbrev ComplexNForm (n : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace (Model (2 * n)) X]
    [IsManifold (𝓡 (2 * n)) ∞ X] :=
  (x : X) → (TangentSpace (𝓡 (2 * n)) x) [⋀^Fin n]→ₗ[ℝ] ℂ

/-- The derivative of the inverse of the chart at `p`: the identification of the model space with
the tangent space of `X` at the corresponding point of the chart. -/
noncomputable def chartDeriv (p : X) (y : Model (2 * n)) :
    TangentSpace (𝓡 (2 * n)) y →L[ℝ]
      TangentSpace (𝓡 (2 * n)) ((extChartAt (𝓡 (2 * n)) p).symm y) :=
  mfderiv (𝓡 (2 * n)) (𝓡 (2 * n)) (extChartAt (𝓡 (2 * n)) p).symm y

/-- The components `g_{ab}(y)` of a metric in the chart at `p`. -/
noncomputable def coordMetric (g : MetricField n X) (p : X) (y : Model (2 * n))
    (a b : Model (2 * n)) : ℝ :=
  g ((extChartAt (𝓡 (2 * n)) p).symm y) (chartDeriv p y a) (chartDeriv p y b)

/-- The matrix `g_{ij}(y)` of a metric in the chart at `p`. -/
noncomputable def coordMetricMatrix (g : MetricField n X) (p : X) (y : Model (2 * n)) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun i j => coordMetric g p y (basisVec i) (basisVec j)

/-- The Christoffel symbols `Γ^m_{ij}(y)` of a metric in the chart at `p`, from the first
derivatives of the metric components. -/
noncomputable def coordChristoffel (g : MetricField n X) (p : X) (m i j : Fin (2 * n))
    (y : Model (2 * n)) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin (2 * n), (coordMetricMatrix g p y)⁻¹ m l *
    (partDeriv (fun z => coordMetric g p z (basisVec j) (basisVec l)) i y +
     partDeriv (fun z => coordMetric g p z (basisVec i) (basisVec l)) j y -
     partDeriv (fun z => coordMetric g p z (basisVec i) (basisVec j)) l y)

/-- The Christoffel correction `∑_{ij} Γ^m_{ij} a^i b^j` of two vectors given in chart
coordinates. -/
noncomputable def gammaApp (g : MetricField n X) (p : X) (y : Model (2 * n))
    (a b : Model (2 * n)) : Model (2 * n) :=
  ∑ m : Fin (2 * n), (∑ i : Fin (2 * n), ∑ j : Fin (2 * n),
    coordChristoffel g p m i j y * a i * b j) • basisVec m

/-- The components `ω_{jk}(y)` of a two-form in the chart at `p`. -/
noncomputable def twoFormComp
    (symp : (x : X) → TangentSpace (𝓡 (2 * n)) x →L[ℝ] TangentSpace (𝓡 (2 * n)) x →L[ℝ] ℝ)
    (p : X) (j k : Fin (2 * n)) (y : Model (2 * n)) : ℝ :=
  symp ((extChartAt (𝓡 (2 * n)) p).symm y) (chartDeriv p y (basisVec j))
    (chartDeriv p y (basisVec k))

/-- A Calabi–Yau structure of complex dimension `n` on the real `2n`-manifold `X`: a symplectic form
`ω`, a Calabi–Yau metric `g`, the compatible complex structure `J`, and a holomorphic volume form
`Ω` of pointwise norm one. -/
structure CalabiYau (n : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace (Model (2 * n)) X]
    [IsManifold (𝓡 (2 * n)) ∞ X] where
  /-- the Calabi–Yau metric (Ricci flat Kähler metric) -/
  g : MetricField n X
  g_symm : ∀ (x : X) (v w : TangentSpace (𝓡 (2 * n)) x), g x v w = g x w v
  g_pos : ∀ (x : X) (v : TangentSpace (𝓡 (2 * n)) x), v ≠ 0 → 0 < g x v v
  /-- the symplectic form -/
  symp : (x : X) → TangentSpace (𝓡 (2 * n)) x →L[ℝ] TangentSpace (𝓡 (2 * n)) x →L[ℝ] ℝ
  symp_skew : ∀ (x : X) (v w : TangentSpace (𝓡 (2 * n)) x), symp x v w = -symp x w v
  symp_nondegenerate : ∀ (x : X) (v : TangentSpace (𝓡 (2 * n)) x),
    (∀ w : TangentSpace (𝓡 (2 * n)) x, symp x v w = 0) → v = 0
  /-- closedness of `ω`: the alternating sum of the derivatives of its chart components vanishes -/
  symp_closed : ∀ (p : X) (i j k : Fin (2 * n)) (y : Model (2 * n)),
    partDeriv (fun z => twoFormComp symp p j k z) i y -
      partDeriv (fun z => twoFormComp symp p i k z) j y +
      partDeriv (fun z => twoFormComp symp p i j z) k y = 0
  /-- the complex structure -/
  J : (x : X) → TangentSpace (𝓡 (2 * n)) x →L[ℝ] TangentSpace (𝓡 (2 * n)) x
  J_sq : ∀ (x : X) (v : TangentSpace (𝓡 (2 * n)) x), J x (J x v) = -v
  symp_eq_g_J : ∀ (x : X) (v w : TangentSpace (𝓡 (2 * n)) x), symp x v w = g x (J x v) w
  /-- the holomorphic volume form -/
  Ω : ComplexNForm n X
  /-- `Ω` has type `(n,0)`: it is complex multilinear for the complex structure `J` -/
  Ω_type : ∀ (x : X) (v : Fin n → TangentSpace (𝓡 (2 * n)) x),
    Ω x (fun i => J x (v i)) = (Complex.I : ℂ) ^ n * Ω x v
  /-- `Ω` has pointwise norm one for orthonormal frames of the metric `g` -/
  Ω_unit : ∀ (x : X) (v : Fin n → TangentSpace (𝓡 (2 * n)) x),
    (∀ i j : Fin n, g x (v i) (v j) = if i = j then 1 else 0) → ‖Ω x v‖ = 1
  /-- the Calabi–Yau condition: `J` is the integrable complex structure of the Kähler manifold `X`
  and its Kähler metric `g` is Ricci flat (equivalently `Ω` is parallel) -/
  calabiYau : Prop

end Ambient

section Lagrangian

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Model (2 * n)) X]
  [IsManifold (𝓡 (2 * n)) ∞ X] {CY : CalabiYau n X}
  {L : Type*} [TopologicalSpace L] [ChartedSpace (Model n) L] [IsManifold (𝓡 n) ∞ L]

/-- A Lagrangian embedding of the `n`-manifold `L` in the Calabi–Yau `2n`-manifold `X`: a smooth
embedding all of whose tangent spaces are isotropic for the symplectic form `ω`. -/
structure LagrangianEmbedding (n : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (Model (2 * n)) X] [IsManifold (𝓡 (2 * n)) ∞ X] (CY : CalabiYau n X)
    (L : Type*) [TopologicalSpace L] [ChartedSpace (Model n) L] [IsManifold (𝓡 n) ∞ L] where
  toFun : L → X
  smooth : ContMDiff (𝓡 n) (𝓡 (2 * n)) ∞ toFun
  isEmbedding : Topology.IsEmbedding toFun
  lagrangian : ∀ (x : L) (v w : TangentSpace (𝓡 n) x),
    CY.symp (toFun x) (mfderiv (𝓡 n) (𝓡 (2 * n)) toFun x v)
      (mfderiv (𝓡 n) (𝓡 (2 * n)) toFun x w) = 0

/-- An oriented, graded Lagrangian: a Lagrangian embedding with a volume form `d V_L` (a
nowhere-vanishing alternating `n`-form) and a continuous lift `phase` of the phase angle of
`Ω|_L = e^{i ϑ} d V_L`. -/
structure GradedLagrangian (n : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (Model (2 * n)) X] [IsManifold (𝓡 (2 * n)) ∞ X] (CY : CalabiYau n X)
    (L : Type*) [TopologicalSpace L] [ChartedSpace (Model n) L] [IsManifold (𝓡 n) ∞ L] where
  toFun : L → X
  smooth : ContMDiff (𝓡 n) (𝓡 (2 * n)) ∞ toFun
  isEmbedding : Topology.IsEmbedding toFun
  lagrangian : ∀ (x : L) (v w : TangentSpace (𝓡 n) x),
    CY.symp (toFun x) (mfderiv (𝓡 n) (𝓡 (2 * n)) toFun x v)
      (mfderiv (𝓡 n) (𝓡 (2 * n)) toFun x w) = 0
  /-- the volume form of the orientation of `L` -/
  vol : (x : L) → (TangentSpace (𝓡 n) x) [⋀^Fin n]→ₗ[ℝ] ℝ
  vol_ne_zero : ∀ x : L, ∃ v : Fin n → TangentSpace (𝓡 n) x, vol x v ≠ 0
  /-- the lift of the phase angle -/
  phase : L → ℝ
  phase_continuous : Continuous phase
  phase_spec : ∀ (x : L) (v : Fin n → TangentSpace (𝓡 n) x),
    (∀ i j : Fin n, CY.g (toFun x) (mfderiv (𝓡 n) (𝓡 (2 * n)) toFun x (v i))
        (mfderiv (𝓡 n) (𝓡 (2 * n)) toFun x (v j)) = if i = j then 1 else 0) →
      vol x v = 1 →
      CY.Ω (toFun x) (fun i => mfderiv (𝓡 n) (𝓡 (2 * n)) toFun x (v i)) =
        Complex.exp (Complex.I * (phase x : ℂ))

/-- The Lagrangian embedding underlying a graded Lagrangian. -/
def GradedLagrangian.toEmbedding (E : GradedLagrangian n X CY L) :
    LagrangianEmbedding n X CY L :=
  { toFun := E.toFun, smooth := E.smooth, isEmbedding := E.isEmbedding,
    lagrangian := E.lagrangian }

/-- `E` is special Lagrangian when its phase angle is constant on `L`. -/
def IsSpecialLagrangian (E : GradedLagrangian n X CY L) : Prop :=
  ∀ x y : L, E.phase x = E.phase y

/-- `E` is almost calibrated when its lifted phase lies in `(-π/2, π/2)` up to a shift of the
interval by an integer multiple of `π`, as on the source page. -/
def IsAlmostCalibrated (E : GradedLagrangian n X CY L) : Prop :=
  ∃ k : ℤ, ∀ x : L,
    -(Real.pi / 2) < E.phase x - (k : ℝ) * Real.pi ∧
      E.phase x - (k : ℝ) * Real.pi < Real.pi / 2

/-- The data of the conjecture: an oriented, graded, almost-calibrated Lagrangian together with the
assertion that it is stable in the sense of Thomas. -/
structure StableGradedLagrangian (n : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (Model (2 * n)) X] [IsManifold (𝓡 (2 * n)) ∞ X] (CY : CalabiYau n X)
    (L : Type*) [TopologicalSpace L] [ChartedSpace (Model n) L] [IsManifold (𝓡 n) ∞ L] where
  toGraded : GradedLagrangian n X CY L
  almostCalibrated : IsAlmostCalibrated toGraded
  /-- Thomas stability: whenever `(L, ϑ)` is a graded Lagrangian connected sum
  `(L₁, ϑ₁) # (L₂, ϑ₂)` of almost-calibrated graded Lagrangians, the average phases `θᵢ` of the
  summands (the arguments of `∫_{Lᵢ} Ω`) satisfy `θ₁ < θ₂`. -/
  isThomasYauStable : Prop

end Lagrangian

section Flow

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Model (2 * n)) X]
  [IsManifold (𝓡 (2 * n)) ∞ X] {CY : CalabiYau n X}
  {L : Type*} [TopologicalSpace L] [ChartedSpace (Model n) L] [IsManifold (𝓡 n) ∞ L]

/-- The coordinate expression of the Lagrangian `F t` around `x`, in the chart of `X` at the
point `(F t) x`. -/
noncomputable def immersionCurve (F : ℝ → LagrangianEmbedding n X CY L) (t : ℝ) (x : L) :
    Model n → Model (2 * n) :=
  fun u => extChartAt (𝓡 (2 * n)) ((F t).toFun x)
    ((F t).toFun ((extChartAt (𝓡 n) x).symm u))

/-- The tangent frame field `∂_i` of the Lagrangian `F t`, in the coordinates of the chart of `X`
at `(F t) x`, as a function of the chart coordinate on `L`. -/
noncomputable def frameField (F : ℝ → LagrangianEmbedding n X CY L) (t : ℝ) (x : L)
    (i : Fin n) : Model n → Model (2 * n) :=
  fun u => fderiv ℝ (immersionCurve F t x) u (basisVec i)

/-- The chart coordinates of the tangent frame `∂_i` of the Lagrangian `F t` at `x`. -/
noncomputable def frameVec (F : ℝ → LagrangianEmbedding n X CY L) (t : ℝ) (x : L)
    (i : Fin n) : Model (2 * n) :=
  frameField F t x i (extChartAt (𝓡 n) x x)

/-- The velocity of the family at time `t`, in the chart of `X` at `(F t) x`. -/
noncomputable def velocityCoord (F : ℝ → LagrangianEmbedding n X CY L) (t : ℝ) (x : L) :
    Model (2 * n) :=
  let Φ := extChartAt (𝓡 (2 * n)) ((F t).toFun x)
  fderiv ℝ (fun s : ℝ => Φ ((F s).toFun x)) t 1

/-- The mean curvature vector of the Lagrangian `F t` at `x`, in the chart of `X` at `(F t) x`:
the trace `h^{ij} II_{ij}` of the second fundamental form of the parametrised Lagrangian with
respect to the Calabi–Yau metric `g`, taken over the tangent frame `∂_i` of `L` and projected onto
the normal bundle by the metric. -/
noncomputable def meanCurvatureCoord (F : ℝ → LagrangianEmbedding n X CY L) (t : ℝ) (x : L) :
    Model (2 * n) :=
  let p := (F t).toFun x
  let y₀ := immersionCurve F t x (extChartAt (𝓡 n) x x)
  let V := frameVec F t x
  let h : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => coordMetric CY.g p y₀ (V i) (V j)
  let W : Fin n → Fin n → Model (2 * n) := fun i j =>
    fderiv ℝ (frameField F t x j) (extChartAt (𝓡 n) x x) (basisVec i) +
      gammaApp CY.g p y₀ (V i) (V j)
  let II : Fin n → Fin n → Model (2 * n) := fun i j =>
    W i j - ∑ a : Fin n, ∑ b : Fin n,
      ((h⁻¹) a b * coordMetric CY.g p y₀ (W i j) (V b)) • V a
  ∑ i : Fin n, ∑ j : Fin n, (h⁻¹) i j • II i j

/-- `F` solves the Lagrangian mean curvature flow with respect to the Calabi–Yau metric: it is a
smooth family of Lagrangian embeddings of `L` whose normal velocity is the mean curvature vector,
`d F_t / d t = H_{F_t}`, at every time `t ≥ 0`. -/
def IsLagrangianMCF (F : ℝ → LagrangianEmbedding n X CY L) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (2 * n)) ∞ (fun P : ℝ × L => (F P.1).toFun P.2)
      (Set.Ici (0 : ℝ) ×ˢ Set.univ) ∧
    ∀ (t : ℝ), 0 ≤ t → ∀ x : L,
      velocityCoord F t x = meanCurvatureCoord F t x

/-- The family is a Hamiltonian isotopy: at every time the velocity of the family is a Hamiltonian
vector field of the Calabi–Yau symplectic form, so the Lagrangians stay in one Hamiltonian isotopy
class. -/
def IsHamiltonianIsotopy (F : ℝ → LagrangianEmbedding n X CY L) : Prop :=
  ∀ (t : ℝ) (x : L), ∃ H : X → ℝ,
    ContMDiff (𝓡 (2 * n)) 𝓘(ℝ, ℝ) ∞ H ∧
      ∀ v : TangentSpace (𝓡 (2 * n)) ((F t).toFun x),
        CY.symp ((F t).toFun x)
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 (2 * n)) (fun s : ℝ => (F s).toFun x) t 1) v =
          mfderiv (𝓡 (2 * n)) 𝓘(ℝ, ℝ) H ((F t).toFun x) v

/-- Two Lagrangian embeddings are Hamiltonian isotopic when a Hamiltonian isotopy of Lagrangian
embeddings carries one to the other. -/
def HamiltonianIsotopic (E E' : LagrangianEmbedding n X CY L) : Prop :=
  ∃ F : ℝ → LagrangianEmbedding n X CY L,
    (∀ x : L, (F 0).toFun x = E.toFun x) ∧
      (∀ x : L, (F 1).toFun x = E'.toFun x) ∧ IsHamiltonianIsotopy F

/-- The family converges to the Lagrangian embedding `E` when its embeddings converge to `E`
pointwise. -/
def ConvergesTo (F : ℝ → LagrangianEmbedding n X CY L) (E : LagrangianEmbedding n X CY L) : Prop :=
  ∀ x : L, Filter.Tendsto (fun t : ℝ => (F t).toFun x) Filter.atTop (nhds (E.toFun x))

end Flow

/-- Thomas–Yau conjecture, as the source states it: if an oriented, graded, almost-calibrated
Lagrangian `L` in a Calabi–Yau manifold is stable, then the Lagrangian mean curvature flow starting
at `L` exists for all time and converges to a special Lagrangian representative in the Hamiltonian
isotopy class `[L]`. -/
theorem main :
    ∀ (n : ℕ), 0 < n →
      ∀ (X : Type*) [TopologicalSpace X] [ChartedSpace (Model (2 * n)) X]
        [IsManifold (𝓡 (2 * n)) ∞ X] (CY : CalabiYau n X)
        (L : Type*) [TopologicalSpace L] [ChartedSpace (Model n) L] [IsManifold (𝓡 n) ∞ L]
        (S : StableGradedLagrangian n X CY L),
        S.isThomasYauStable →
        ∃ (F : ℝ → LagrangianEmbedding n X CY L) (G : GradedLagrangian n X CY L),
          (∀ x : L, (F 0).toFun x = S.toGraded.toFun x) ∧
            IsLagrangianMCF F ∧
            IsSpecialLagrangian G ∧
            HamiltonianIsotopic S.toGraded.toEmbedding G.toEmbedding ∧
            ConvergesTo F G.toEmbedding := by
  sorry

end OMA.S_wpc_thomas_yau_conjecture
