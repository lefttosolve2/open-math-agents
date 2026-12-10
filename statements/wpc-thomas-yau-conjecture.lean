import Mathlib

/-!
# Thomas–Yau conjecture

Source: https://en.wikipedia.org/wiki/Thomas%E2%80%93Yau_conjecture
Credit: @itsreiji

On a Calabi–Yau manifold, a graded Lagrangian submanifold satisfying a suitable stability
condition (Thomas–Yau stability) has a Lagrangian mean curvature flow that exists for all
time and converges to a special Lagrangian in its Hamiltonian isotopy class.  Joyce
proposed a refined version allowing singularities and surgeries along the flow; the
statement here is the smooth version.

The graph of the objects used (and why) is in the docstrings below: Mathlib has smooth
manifolds, tangent spaces, Riemannian metrics and Hausdorff measure, but no Kähler or
Calabi–Yau manifolds, differential forms, Lagrangian submanifolds, mean curvature flow or
Hamiltonian isotopy, so those are defined here in charts, completely, as in
`aist-compact-4d-shrinking-ricci-solitons`.

## Reading of the source (for the reviewer)

The source summarizes the conjecture in one sentence.  This file states the standard
smooth form of Thomas–Yau (2002): `X` is Calabi–Yau of complex dimension `d ≥ 1`, `L` is a
compact connected graded Lagrangian, and Thomas–Yau stability implies the existence for
all time of the Lagrangian mean curvature flow and its convergence to a special
Lagrangian Hamiltonian isotopic to `L`.

Points where the source is read with a convention, all flagged here:

* `L` is compact, connected and nonempty: the flow's long-time existence and convergence
  are only meaningful for a closed Lagrangian, and this is the setting of the conjecture.
* `X` is assumed to be a `MetricSpace` whose topology is the manifold topology: the
  Riemannian metric induces a metric, which is the standard setting, and the mass
  (`d`-dimensional Hausdorff measure) needs it.
* Thomas–Yau stability is stated as: the phase lies in an interval of length `< π`
  (the phase window), and `L` minimizes mass among Lagrangians Hamiltonian isotopic to it
  whose phase lies in that window.  Uniqueness of the minimizer, a strengthening used in
  the literature, is not asserted, since the source only asks for "a suitable stability
  condition".
* The flow is the standard Lagrangian mean curvature flow equation `∂_t F = H` with
  exact mean curvature one-form, and convergence is `C^∞` convergence in charts.
-/

namespace OMA.S_wpc_thomas_yau_conjecture

open Bundle Filter MeasureTheory Set
open scoped Bundle ContDiff ENNReal Manifold MeasureTheory NNReal Topology

universe u

variable {d : ℕ}

/-- The Euclidean model of the ambient real manifold, of real dimension `2 * d`. -/
abbrev Model (d : ℕ) : Type := EuclideanSpace ℝ (Fin (2 * d))

/-- The Euclidean model of the Lagrangian, of real dimension `d`. -/
abbrev LModel (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Standard coordinate basis vector `e_i`. -/
noncomputable def basisVec {m : ℕ} (i : Fin m) : EuclideanSpace ℝ (Fin m) :=
  EuclideanSpace.single i (1 : ℝ)

/-- Coordinate directional derivative `∂_i φ (y)`. -/
noncomputable def partialDeriv {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) (i : Fin m)
    (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  fderiv ℝ φ y (basisVec i)

/-- Coordinate directional derivative of a vector-valued map. -/
noncomputable def partialDerivVec {m n : ℕ} (F : EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin n)) (i : Fin m) (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ F y (basisVec i)

section Ambient

variable (X : Type u) [TopologicalSpace X] [ChartedSpace (Model d) X]
  [IsManifold 𝓘(ℝ, Model d) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Model d) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Model d) ∞ (Model d)
    (fun x : X => TangentSpace 𝓘(ℝ, Model d) x)]

/-- The tangent fiber at `x`. -/
abbrev Tang (d : ℕ) {X : Type u} [TopologicalSpace X] [ChartedSpace (Model d) X]
    (x : X) : Type := TangentSpace 𝓘(ℝ, Model d) x

/-- Metric coefficients `g_{ij}(y)` in the chart around `x`. -/
noncomputable def metricInChart (x : X) (y : Model d) :
    Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
  let c := chartAt (Model d) x
  let D := mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) c.symm y
  Matrix.of fun i j => inner ℝ (D (basisVec i)) (D (basisVec j))

/-- Inverse metric matrix `g^{ij}(y)` in the chart around `x`. -/
noncomputable def invMetricInChart (x : X) (y : Model d) :
    Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
  (metricInChart X x y)⁻¹

/-- Levi-Civita Christoffel symbols `Γ^k_{ij}(y)` in the chart around `x`. -/
noncomputable def christoffelInChart (x : X) (k i j : Fin (2 * d)) (y : Model d) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin (2 * d), invMetricInChart X x y k l *
    (partialDeriv (fun z => metricInChart X x z j l) i y +
     partialDeriv (fun z => metricInChart X x z i l) j y -
     partialDeriv (fun z => metricInChart X x z i j) l y)

/-- A complex-valued differential form of degree `k`, alternating and continuous in each
fiber. -/
abbrev Form (k : ℕ) := (z : X) → Tang d (X := X) z [⋀^Fin k]→L[ℝ] ℂ

/-- The charted expression of a `k`-form: pull the vectors back to the chart by the
differential of the inverse chart. -/
noncomputable def formInChart {k : ℕ} (Omega : Form (d := d) (X := X) k) (x : X) :
    Model d → Model d [⋀^Fin k]→L[ℝ] ℂ :=
  let c := chartAt (Model d) x
  fun y : Model d =>
    let D : Model d →L[ℝ] Tang d (X := X) (c.symm y) :=
      mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) c.symm y
    (Omega (c.symm y)).compContinuousLinearMap D

/-- The index `a : Fin k` skipped when the `r`-th slot of a `(k+1)`-tuple is removed. -/
def removeIdx {k : ℕ} (r : Fin (k + 1)) (a : Fin k) : Fin (k + 1) :=
  if h : (a : ℕ) < (r : ℕ) then ⟨a, Nat.lt_trans h r.isLt⟩
  else ⟨(a : ℕ) + 1, Nat.succ_lt_succ a.isLt⟩

/-- A differential form is closed: its exterior derivative vanishes.  In charts with
constant coordinate vector fields the exterior derivative of a `k`-form `F` is
`(dF)(v₀, …, v_k) = Σ_r (-1)^r ∂_{v_r} (F(…, v̂_r, …))`. -/
def IsClosedForm {k : ℕ} (Omega : Form (d := d) (X := X) k) : Prop :=
  ∀ x (y : Model d) (_hy : y ∈ (chartAt (Model d) x).target) (v : Fin (k + 1) → Model d),
    ∑ r : Fin (k + 1), (-1 : ℂ) ^ (r : ℕ) *
      fderiv ℝ (fun z =>
        formInChart (d := d) (X := X) Omega x z (fun a : Fin k => v (removeIdx r a))) y (v r) = 0

end Ambient

section CalabiYau

variable (X : Type u) [TopologicalSpace X] [ChartedSpace (Model d) X]
  [IsManifold 𝓘(ℝ, Model d) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Model d) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Model d) ∞ (Model d)
    (fun x : X => TangentSpace 𝓘(ℝ, Model d) x)]

/-- The charted expression of a tangent-space endomorphism `J`. -/
noncomputable def endomInChart
    (J : (x : X) → Tang d (X := X) x →L[ℝ] Tang d (X := X) x) (p : X) (y : Model d) :
    Model d →L[ℝ] Model d :=
  let c := chartAt (Model d) p
  let q := c.symm y
  let dInv := mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) c.symm y
  let dFwd := mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) c q
  (dFwd.comp (J q)).comp dInv

/-- The charted expression of a real two-form `omega`. -/
noncomputable def twoFormInChart
    (omega : (x : X) → Tang d (X := X) x → Tang d (X := X) x → ℝ) (x : X) :
    Model d → Model d → Model d → ℝ :=
  let c := chartAt (Model d) x
  fun y u v => omega (c.symm y)
    (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) c.symm y u)
    (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) c.symm y v)

/-- A real two-form is closed when `d omega = 0`, in chart coordinates. -/
def IsClosedTwoForm
    (omega : (x : X) → Tang d (X := X) x → Tang d (X := X) x → ℝ) : Prop :=
  ∀ x (y : Model d) (_hy : y ∈ (chartAt (Model d) x).target) (u v w : Model d),
    fderiv ℝ (fun z => twoFormInChart X omega x z v w) y u +
    fderiv ℝ (fun z => twoFormInChart X omega x z w u) y v +
    fderiv ℝ (fun z => twoFormInChart X omega x z u v) y w = 0


/-- The Calabi–Yau structure on `X`: an almost complex structure `J` (`J² = -1`) orthogonal
for the Riemannian metric, the Kähler form `omega = g (J ·) ·` (closed), and a holomorphic
volume form `Omega` (a complex-valued `d`-form), nowhere zero, closed, and of unit norm on
`g`-orthonormal frames.  A Kähler metric with a nowhere-zero closed unit `(d,0)`-form is
exactly Calabi–Yau: the form is then parallel, so the metric is Ricci flat. -/
structure CalabiYauData where
  /-- The almost complex structure, a bundle endomorphism. -/
  J : (x : X) → Tang d (X := X) x →L[ℝ] Tang d (X := X) x
  /-- `J` is smooth: its charted components are `C^∞`. -/
  J_smooth : ∀ x (i : Fin (2 * d)), ContDiffOn ℝ ∞ (fun y : Model d =>
    (endomInChart X J x y) (basisVec i) i) (chartAt (Model d) x).target
  /-- `J` is `g`-orthogonal. -/
  g_J : ∀ (x : X) (u v : Tang d (X := X) x),
    inner ℝ (J x u) (J x v) = inner ℝ u v
  /-- `J` is an almost complex structure. -/
  J_sq : ∀ (x : X) (v : Tang d (X := X) x), J x (J x v) = -v
  /-- The Kähler form `omega = g (J ·) ·`. -/
  omega : (x : X) → Tang d (X := X) x → Tang d (X := X) x → ℝ
  omega_def : ∀ (x : X) (u v : Tang d (X := X) x), omega x u v = inner ℝ (J x u) v
  /-- The Kähler form is closed. -/
  omega_closed : IsClosedTwoForm (d := d) (X := X) omega
  /-- The holomorphic volume form. -/
  Omega : Form (d := d) (X := X) d
  /-- `Omega` is smooth: its charted expressions are `C^∞`. -/
  Omega_smooth : ∀ x, ContDiffOn ℝ ∞ (formInChart (d := d) (X := X) Omega x)
    (chartAt (Model d) x).target
  /-- `Omega` is nowhere zero. -/
  Omega_ne_zero : ∀ z, Omega z ≠ 0
  /-- `Omega` is a `(d,0)`-form: it is complex linear in the almost complex structure. -/
  Omega_is_d0 : ∀ (x : X) (v : Fin d → Tang d (X := X) x) (i : Fin d),
    Omega x (Function.update v i (J x (v i))) = Complex.I * Omega x v
  /-- `Omega` is closed. -/
  Omega_closed : IsClosedForm (X := X) Omega
  /-- `Omega` has unit norm on `g`-orthonormal frames (the Calabi–Yau normalization). -/
  Omega_unit : ∀ (x : X) (v : Fin d → Tang d (X := X) x), Orthonormal ℝ v → ‖Omega x v‖ = 1

end CalabiYau


section Lagrangian

variable (X : Type u) [TopologicalSpace X] [ChartedSpace (Model d) X]
  [IsManifold 𝓘(ℝ, Model d) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Model d) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Model d) ∞ (Model d)
    (fun x : X => TangentSpace 𝓘(ℝ, Model d) x)]
  (CY : CalabiYauData (d := d) X)

variable (L : Type u) [TopologicalSpace L] [ChartedSpace (LModel d) L]
  [IsManifold 𝓘(ℝ, LModel d) ∞ L]

/-- A smooth injective immersion `f : L → X` whose image is Lagrangian: isotropic for the
Kähler form and of maximal isotropic rank `d`. -/
structure LagrangianImmersionData (f : L → X) : Prop where
  /-- The map is smooth. -/
  smooth : ContMDiff 𝓘(ℝ, LModel d) 𝓘(ℝ, Model d) ∞ f
  /-- The map is injective. -/
  injective : Function.Injective f
  /-- The differential is injective at every point (an immersion). -/
  immersion : ∀ y, Function.Injective
    (mfderiv 𝓘(ℝ, LModel d) 𝓘(ℝ, Model d) f y)
  /-- The image is isotropic for the Kähler form. -/
  isotropic : ∀ (y : L) (u v : TangentSpace 𝓘(ℝ, LModel d) y),
    CY.omega (f y)
      (mfderiv 𝓘(ℝ, LModel d) 𝓘(ℝ, Model d) f y u)
      (mfderiv 𝓘(ℝ, LModel d) 𝓘(ℝ, Model d) f y v) = 0
  /-- The image has maximal isotropic rank: a `d`-dimensional tangent space. -/
  lagrangian_rank : ∀ y, Module.finrank ℝ
    (LinearMap.range ((mfderiv 𝓘(ℝ, LModel d) 𝓘(ℝ, Model d) f y).toLinearMap :
      TangentSpace 𝓘(ℝ, LModel d) y →ₗ[ℝ] TangentSpace 𝓘(ℝ, Model d) (f y))) = d

end Lagrangian

section Grading

variable (X : Type u) [TopologicalSpace X] [ChartedSpace (Model d) X]
  [IsManifold 𝓘(ℝ, Model d) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Model d) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Model d) ∞ (Model d)
    (fun x : X => TangentSpace 𝓘(ℝ, Model d) x)]
  (CY : CalabiYauData (d := d) X)
  (L : Type u) [TopologicalSpace L] [ChartedSpace (LModel d) L]
  [IsManifold 𝓘(ℝ, LModel d) ∞ L]

/-- A graded Lagrangian in the Calabi–Yau `X`: a Lagrangian immersion `f` together with a
smooth phase `theta : L → ℝ` such that the holomorphic volume form restricted to `L` is
`exp (2 π i theta)` times a real nowhere-zero `d`-form `vol` on `L`.  This says exactly
that `exp (2 π i theta)` is the phase of `Omega` along `L`. -/
structure GradedLagrangian (f : L → X) extends LagrangianImmersionData X CY L f where
  /-- The phase function. -/
  theta : L → ℝ
  /-- The phase is smooth. -/
  theta_smooth : ContMDiff 𝓘(ℝ, LModel d) 𝓘(ℝ, ℝ) ∞ theta
  /-- The real volume form along `L` whose phase is `theta`. -/
  vol : (y : L) → TangentSpace 𝓘(ℝ, LModel d) y [⋀^Fin d]→L[ℝ] ℝ
  /-- The volume form is nowhere zero. -/
  vol_ne_zero : ∀ y, vol y ≠ 0
  /-- The grading equation: `Omega` on `L` is `exp (2 π i theta)` times `vol`. -/
  phase_eq : ∀ (y : L) (v : Fin d → TangentSpace 𝓘(ℝ, LModel d) y),
    CY.Omega (f y) (fun i => mfderiv 𝓘(ℝ, LModel d) 𝓘(ℝ, Model d) f y (v i)) =
      Complex.exp (2 * Real.pi * Complex.I * theta y) * (vol y v : ℂ)

/-- A graded Lagrangian is special when its phase is locally constant. -/
def IsSpecialLagrangian {f : L → X} (G : GradedLagrangian X CY L f) : Prop :=
  IsLocallyConstant (G.theta : L → ℝ)

end Grading

section MeanCurvatureFlow

variable (X : Type u) [TopologicalSpace X] [ChartedSpace (Model d) X]
  [IsManifold 𝓘(ℝ, Model d) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Model d) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Model d) ∞ (Model d)
    (fun x : X => TangentSpace 𝓘(ℝ, Model d) x)]
  (CY : CalabiYauData (d := d) X)
  (L : Type u) [TopologicalSpace L] [ChartedSpace (LModel d) L]
  [IsManifold 𝓘(ℝ, LModel d) ∞ L]

/-- Coordinate expression of the tangent map `df` in the charts around `y` and `f y`. -/
noncomputable def dfInChart (f : L → X) (y : L) (_z : LModel d) :
    LModel d →L[ℝ] Model d :=
  mfderiv 𝓘(ℝ, LModel d) 𝓘(ℝ, Model d) f y

/-- The induced metric `h_{ij}(z)` of the immersion `f`, in the chart around `y`. -/
noncomputable def inducedMetricInChart (f : L → X) (y : L) (z : LModel d) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => inner ℝ
    ((mfderiv 𝓘(ℝ, LModel d) 𝓘(ℝ, Model d) f ((chartAt (LModel d) y).symm z)) (basisVec i))
    ((mfderiv 𝓘(ℝ, LModel d) 𝓘(ℝ, Model d) f ((chartAt (LModel d) y).symm z)) (basisVec j))

/-- The Laplace–Beltrami trace of the immersion `f` at `y`, in the coordinates of the
chart around `f y`:
`Δ^k = (1/√det h) ∂_i (√det h · h^{ij} ∂_j F^k) + h^{ij} Γ^k_{ab} ∂_i F^a ∂_j F^b`,
where `h` is the induced metric and `Γ` the Christoffel symbols of the ambient metric. -/
noncomputable def laplacianInChart (f : L → X) (y : L) :
    Model d :=
  let x := f y
  let cL := chartAt (LModel d) y
  let cX := chartAt (Model d) x
  let F : LModel d → Model d := fun z => cX (f (cL.symm z))
  let h : LModel d → Matrix (Fin d) (Fin d) ℝ := inducedMetricInChart X L f y
  let z₀ : LModel d := cL y
  let sd : LModel d → ℝ := fun z => Real.sqrt (Matrix.det (h z))
  WithLp.toLp 2 (fun k =>
    (1 / sd z₀) * ∑ i : Fin d,
      partialDeriv (fun z => sd z * ∑ j : Fin d, (h z)⁻¹ i j * (partialDerivVec F j z) k) i z₀ +
    ∑ i : Fin d, ∑ j : Fin d, (h z₀)⁻¹ i j *
      (∑ a : Fin (2 * d), ∑ b : Fin (2 * d),
        christoffelInChart X x k a b (cX x) *
          (partialDerivVec F i z₀) a * (partialDerivVec F j z₀) b))

/-- The mean curvature vector of the immersion `f` at `y`: the normal part (for the induced
metric) of the Laplace–Beltrami trace `laplacianInChart`, i.e. the `g`-trace of the second
fundamental form, in the coordinates of the chart around `f y`. -/
noncomputable def meanCurvatureInChart (f : L → X) (y : L) :
    Model d :=
  let x := f y
  let cL := chartAt (LModel d) y
  let cX := chartAt (Model d) x
  let F : LModel d → Model d := fun z => cX (f (cL.symm z))
  let z₀ : LModel d := cL y
  let h : Matrix (Fin d) (Fin d) ℝ := inducedMetricInChart X L f y z₀
  let G : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ := metricInChart X x (cX x)
  let df : Fin d → Model d := fun i => partialDerivVec F i z₀
  let lap : Model d := laplacianInChart X L f y
  WithLp.toLp 2 (fun k =>
    lap k - ∑ i : Fin d, ∑ j : Fin d, (h⁻¹) i j *
      (∑ a : Fin (2 * d), ∑ b : Fin (2 * d), G a b * lap a * df i b) * df j k)

end MeanCurvatureFlow

section Flow

variable (X : Type u) [TopologicalSpace X] [ChartedSpace (Model d) X]
  [IsManifold 𝓘(ℝ, Model d) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Model d) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Model d) ∞ (Model d)
    (fun x : X => TangentSpace 𝓘(ℝ, Model d) x)]
  (CY : CalabiYauData (d := d) X)
  (L : Type u) [TopologicalSpace L] [ChartedSpace (LModel d) L]
  [IsManifold 𝓘(ℝ, LModel d) ∞ L]

/-- The velocity at time `t` of the family `F` of maps `L → X` at the point `y`. -/
noncomputable def velocity (F : ℝ → L → X) (t : ℝ) (y : L) :
    Tang d (X := X) (F t y) :=
  mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model d) (fun s => F s y) t 1

/-- `F` is a Lagrangian mean curvature flow starting at `F₀`: a one-parameter family of
Lagrangian embeddings beginning at `F₀` whose velocity is the mean curvature vector, with
the mean curvature one-form exact. -/
structure IsLagrangianMCF (F₀ : L → X) (F : ℝ → L → X) : Prop where
  /-- The flow starts at `F₀`. -/
  starts : F 0 = F₀
  /-- The family is smooth in time and space. -/
  smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, LModel d)) 𝓘(ℝ, Model d) ∞
    (fun p : ℝ × L => F p.1 p.2)
  /-- Every time slice is a Lagrangian embedding. -/
  is_lagrangian : ∀ t, 0 ≤ t → LagrangianImmersionData X CY L (F t)
  /-- The velocity is the mean curvature vector: the flow equation. -/
  velocity_eq_meanCurvature : ∀ (t : ℝ) (_ht : 0 ≤ t) (y : L),
    mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) (chartAt (Model d) (F t y)) (F t y)
      (velocity (X := X) (L := L) F t y) =
    meanCurvatureInChart X L (F t) y
  /-- The mean curvature one-form is exact (the Lagrangian condition is preserved). -/
  meanCurvature_exact : ∀ (t : ℝ) (_ht : 0 ≤ t), ∃ H : X → ℝ,
    ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, ℝ) ∞ H ∧
    ∀ (y : L) (v : Tang d (X := X) (F t y)),
      CY.omega (F t y) (velocity (X := X) (L := L) F t y) v =
        mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, ℝ) H (F t y) v

/-- Smooth convergence of a family of maps `F t : L → X` to a limit map `g`, tested in fixed
charts: for every point of `L`, every order `k`, every compact set of the chart and every
`ε > 0`, the charted `k`-jets of `F t` are eventually within `ε` of those of `g`,
uniformly on the compact set. -/
def ConvergesTo (F : ℝ → L → X) (g : L → X) : Prop :=
  ∀ (y₀ : L) (k : ℕ) (K : Set (LModel d)), IsCompact K →
    K ⊆ (chartAt (LModel d) y₀).target → ∀ ε > 0, ∃ T : ℝ, ∀ t ≥ T, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (fun z =>
          (chartAt (Model d) (g y₀)) (F t ((chartAt (LModel d) y₀).symm z))) z -
        iteratedFDeriv ℝ k (fun z =>
          (chartAt (Model d) (g y₀)) (g ((chartAt (LModel d) y₀).symm z))) z‖ < ε

/-- Two Lagrangian embeddings of `L` are Hamiltonian isotopic when they are joined by a
smooth family of Lagrangian embeddings generated by a time-dependent Hamiltonian vector
field: the velocity is `omega`-dual to the differential of an ambient function. -/
def IsHamiltonianIsotopic (f g : L → X) : Prop :=
  ∃ (Phi : ℝ → L → X) (H : ℝ → X → ℝ),
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, LModel d)) 𝓘(ℝ, Model d) ∞
      (fun p : ℝ × L => Phi p.1 p.2) ∧
    (∀ t, LagrangianImmersionData X CY L (Phi t)) ∧
    Phi 0 = f ∧ Phi 1 = g ∧
    (∀ t, ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, ℝ) ∞ (H t)) ∧
    ∀ (t : ℝ) (y : L) (v : Tang d (X := X) (Phi t y)),
      CY.omega (Phi t y) (velocity (X := X) (L := L) Phi t y) v =
        mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, ℝ) (H t) (Phi t y) v

end Flow

section Stability

variable (X : Type u) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (Model d) X]
  [IsManifold 𝓘(ℝ, Model d) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Model d) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Model d) ∞ (Model d)
    (fun x : X => TangentSpace 𝓘(ℝ, Model d) x)]
  (CY : CalabiYauData (d := d) X)
  (L : Type u) [TopologicalSpace L] [ChartedSpace (LModel d) L]
  [IsManifold 𝓘(ℝ, LModel d) ∞ L]

/-- The mass of a Lagrangian embedding: the `d`-dimensional Hausdorff measure of its image. -/
noncomputable def mass (f : L → X) : ℝ≥0∞ :=
  MeasureTheory.Measure.hausdorffMeasure d (Set.range f)

/-- Thomas–Yau stability of a graded Lagrangian `G`: its phase takes values in an interval
of length `< π`, and no Lagrangian Hamiltonian isotopic to it whose phase also lies in that
interval has smaller mass (it is a mass minimizer in its Hamiltonian isotopy class within
the phase window). -/
def IsThomasYauStable {f : L → X} (G : GradedLagrangian X CY L f) : Prop :=
  ∃ a b : ℝ, b - a < Real.pi ∧ (∀ y, G.theta y ∈ Set.Icc a b) ∧
    ∀ (g : L → X) (_Gg : GradedLagrangian X CY L g),
      (∀ y, _Gg.theta y ∈ Set.Icc a b) →
      IsHamiltonianIsotopic X CY L f g → mass (d := d) X L f ≤ mass (d := d) X L g

end Stability

/-- The Thomas–Yau conjecture: let `X` be a Calabi–Yau manifold of complex dimension
`d ≥ 1` and `L` a compact connected `d`-manifold; then every Thomas–Yau stable graded
Lagrangian in `X` has a Lagrangian mean curvature flow existing for all time that
converges to a special Lagrangian Hamiltonian isotopic to it. -/
theorem main :
    ∀ (d : ℕ), 1 ≤ d →
    ∀ (X : Type u) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
      [ChartedSpace (Model d) X] [IsManifold 𝓘(ℝ, Model d) ∞ X]
      [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Model d) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, Model d) ∞ (Model d)
        (fun x : X => TangentSpace 𝓘(ℝ, Model d) x)],
      ∀ (CY : CalabiYauData (d := d) X)
        (L : Type u) [TopologicalSpace L] [T2Space L] [CompactSpace L]
        [ConnectedSpace L] [Nonempty L]
        [ChartedSpace (LModel d) L] [IsManifold 𝓘(ℝ, LModel d) ∞ L]
        (f : L → X) (G : GradedLagrangian (d := d) (X := X) (CY := CY) (L := L) f),
        IsThomasYauStable (d := d) (X := X) (CY := CY) (L := L) G →
        ∃ (F : ℝ → L → X) (g : L → X),
          IsLagrangianMCF (d := d) (X := X) (CY := CY) (L := L) f F ∧
          ConvergesTo (d := d) (X := X) (L := L) F g ∧
          IsHamiltonianIsotopic (d := d) (X := X) (CY := CY) (L := L) f g ∧
          ∃ Gg : GradedLagrangian (d := d) (X := X) (CY := CY) (L := L) g, IsSpecialLagrangian (d := d) (X := X) (CY := CY) (L := L) Gg := by
  sorry

end OMA.S_wpc_thomas_yau_conjecture
