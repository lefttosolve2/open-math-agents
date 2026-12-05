import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace OMA.S_mo_292695

/-- Closed Euclidean upper half-space `{x ∈ ℝ^d : 0 ≤ x_0}`, the local model for smooth
`d`-dimensional manifolds with boundary (including empty boundary when charts lie in `0 < x_0`). -/
def HalfSpace (d : ℕ) : Set (Fin d → ℝ) :=
  { x | ∀ i : Fin d, i.1 = 0 → 0 ≤ x i }

/-- Orientation-preserving conformal linear maps `CO(G, H) = {λ R : R ∈ SO(G, H), λ > 0}` between
oriented `d`-dimensional inner product spaces with positive-definite Gram matrices `G` and `H`. -/
def ConformalMatrices {d : ℕ} (G H : Matrix (Fin d) (Fin d) ℝ) :
    Set (Matrix (Fin d) (Fin d) ℝ) :=
  { L | 0 < L.det ∧ ∃ c : ℝ, 0 < c ∧ L.transpose * H * L = (c ^ 2) • G }

/-- Hilbert-Schmidt distance on `Hom((ℝ^d, G), (ℝ^d, H))` induced by the metrics `G` and `H`. -/
noncomputable def homDist {d : ℕ} (G H A B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Real.sqrt (Matrix.trace (G⁻¹ * (A - B).transpose * H * (A - B)))

/-- Pointwise distance from a linear map `A` to the conformal cone `CO(G, H)`. -/
noncomputable def distToCO {d : ℕ} (G H A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sInf (homDist G H A '' ConformalMatrices G H)

/-- Coordinate map in `ℝ^d` induced by two half-space charts and a map `f : M → N`. -/
noncomputable def chartRep {d : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (e₁ : OpenPartialHomeomorph M (HalfSpace d)) (e₂ : OpenPartialHomeomorph N (HalfSpace d))
    (f : M → N) (u : Fin d → ℝ) : Fin d → ℝ :=
  @dite _ (u ∈ HalfSpace d) (Classical.propDecidable _)
    (fun hu => (e₂ (f (e₁.symm ⟨u, hu⟩))).1) (fun _ => 0)

/-- Local Jacobian matrix of `f : M → N` at `x : M` in half-space charts `e₁` and `e₂`. -/
noncomputable def localJacobian {d : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (e₁ : OpenPartialHomeomorph M (HalfSpace d)) (e₂ : OpenPartialHomeomorph N (HalfSpace d))
    (f : M → N) (x : M) : Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix' (fderivWithin ℝ (chartRep e₁ e₂ f) (HalfSpace d) (e₁ x).1).toLinearMap

/-- Smooth oriented `d`-dimensional Riemannian manifold-with-boundary structure on `M`. -/
structure OrientedRiemannianStructure (d : ℕ) (M : Type)
    [TopologicalSpace M] [MeasurableSpace M] where
  charts : Set (OpenPartialHomeomorph M (HalfSpace d))
  cover : ∀ x : M, ∃ e ∈ charts, x ∈ e.source
  smooth_transition : ∀ e₁ ∈ charts, ∀ e₂ ∈ charts, ∀ x ∈ e₁.source ∩ e₂.source,
    ContDiffWithinAt ℝ (⊤ : ℕ∞) (chartRep e₁ e₂ id) (HalfSpace d) (e₁ x).1 ∧
      0 < (localJacobian e₁ e₂ id x).det
  metric : OpenPartialHomeomorph M (HalfSpace d) → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ
  metric_posDef : ∀ e ∈ charts, ∀ u ∈ e.target, (metric e u.1).PosDef
  metric_smooth : ∀ e ∈ charts, ∀ i j : Fin d,
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u => metric e u i j) (Subtype.val '' e.target)
  metric_compat : ∀ e₁ ∈ charts, ∀ e₂ ∈ charts, ∀ x ∈ e₁.source ∩ e₂.source,
    metric e₁ (e₁ x).1 = (localJacobian e₁ e₂ id x).transpose * metric e₂ (e₂ x).1 *
      localJacobian e₁ e₂ id x
  vol : MeasureTheory.Measure M
  vol_chart : ∀ e ∈ charts, ∀ s : Set M, MeasurableSet s → s ⊆ e.source →
    vol s = ∫⁻ u in (fun y => (e y).1) '' s,
      ENNReal.ofReal (Real.sqrt ((metric e u).det)) ∂MeasureTheory.volume

/-- Smooth immersions `f : M → N` between smooth `d`-dimensional manifolds with boundary. -/
def IsSmoothImmersion {d : ℕ} {M N : Type} [TopologicalSpace M] [MeasurableSpace M]
    [TopologicalSpace N] [MeasurableSpace N]
    (gM : OrientedRiemannianStructure d M) (gN : OrientedRiemannianStructure d N)
    (f : M → N) : Prop :=
  Continuous f ∧ ∀ x : M, ∀ e₁ ∈ gM.charts, x ∈ e₁.source →
    ∀ e₂ ∈ gN.charts, f x ∈ e₂.source →
      ContDiffWithinAt ℝ (⊤ : ℕ∞) (chartRep e₁ e₂ f) (HalfSpace d) (e₁ x).1 ∧
        Function.Injective (fderivWithin ℝ (chartRep e₁ e₂ f) (HalfSpace d) (e₁ x).1)

/-- Smooth conformal immersions `f : M → N` satisfying `f^* gN = c(x)^2 gM` with `c(x) > 0`. -/
def IsSmoothConformalImmersion {d : ℕ} {M N : Type} [TopologicalSpace M] [MeasurableSpace M]
    [TopologicalSpace N] [MeasurableSpace N]
    (gM : OrientedRiemannianStructure d M) (gN : OrientedRiemannianStructure d N)
    (f : M → N) : Prop :=
  IsSmoothImmersion gM gN f ∧ ∀ x : M, ∀ e₁ ∈ gM.charts, x ∈ e₁.source →
    ∀ e₂ ∈ gN.charts, f x ∈ e₂.source → ∃ c : ℝ, 0 < c ∧
      (localJacobian e₁ e₂ f x).transpose * gN.metric e₂ (e₂ (f x)).1 * localJacobian e₁ e₂ f x =
        (c ^ 2) • gM.metric e₁ (e₁ x).1

/-- Pointwise conformal distortion `dist(df_x, CO(gM_x, gN_{f(x)}))` of a map `f : M → N`. -/
noncomputable def pointwiseDistortion {d : ℕ} {M N : Type}
    [TopologicalSpace M] [MeasurableSpace M] [TopologicalSpace N] [MeasurableSpace N]
    (gM : OrientedRiemannianStructure d M) (gN : OrientedRiemannianStructure d N)
    (f : M → N) (x : M) : ℝ :=
  let e₁ := Classical.choose (gM.cover x)
  let e₂ := Classical.choose (gN.cover (f x))
  distToCO (gM.metric e₁ (e₁ x).1) (gN.metric e₂ (e₂ (f x)).1) (localJacobian e₁ e₂ f x)

/-- Conformal `L^p` distortion energy `E_p(f) = ∫_M dist^p(df_x, CO(gM_x, gN_{f(x)})) dVol_{gM}`. -/
noncomputable def conformalEnergy {d : ℕ} {M N : Type}
    [TopologicalSpace M] [MeasurableSpace M] [TopologicalSpace N] [MeasurableSpace N]
    (gM : OrientedRiemannianStructure d M) (gN : OrientedRiemannianStructure d N)
    (p : ℝ) (f : M → N) : ℝ :=
  ∫ x : M, pointwiseDistortion gM gN f x ^ p ∂gM.vol

/-- Conformal `L^p` rigidity problem for compact connected oriented `d`-dimensional Riemannian
manifolds (possibly with boundary) in the supercritical regime `p > d`. -/
theorem main :
    ∀ (d : ℕ) (p : ℝ), 2 ≤ d → (d : ℝ) < p →
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
        (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
        [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N] [BorelSpace N]
        (gM : OrientedRiemannianStructure d M) (gN : OrientedRiemannianStructure d N),
        (∃ f : M → N, IsSmoothImmersion gM gN f) →
        (⨅ f : { f : M → N // IsSmoothImmersion gM gN f },
          conformalEnergy gM gN p f.1) = 0 →
        ∃ f : M → N, IsSmoothConformalImmersion gM gN f := by
  sorry

end OMA.S_mo_292695
