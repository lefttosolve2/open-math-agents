import Mathlib

/-!
# Volume-preserving variation of a metric with boundary

Source: https://mathoverflow.net/questions/446373

The matrices act on mathlib's tangent spaces, which use the chart centred at
each point as their underlying vector space. Smoothness is tested in fixed
tangent-bundle trivializations. `μ` is the finite reference volume measure of
the starting metric. The conclusion computes the new volume by integrating its
relative density against `μ`. The result holds for any finite reference measure.
-/

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Topology

namespace OMA.S_mo_446373

abbrev ModelVector (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev MetricMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]

section Smoothness

variable [IsManifold (𝓡∂ n) ∞ M]

/-- Columns are the vectors obtained from the fixed tangent frame over the
chart centred at `b`, expressed in the tangent coordinates at `x`. -/
def chartFrame (b x : M) : MetricMatrix n :=
  fun i j =>
    (show ModelVector n from
      (trivializationAt (ModelVector n) (TangentSpace (𝓡∂ n) : M → Type _) b).symmL ℝ x
        (EuclideanSpace.single j 1)) i

def chartMatrix (b x : M) (G : MetricMatrix n) : MetricMatrix n :=
  (chartFrame b x)ᵀ * G * chartFrame b x

def SmoothField (G : M → MetricMatrix n) : Prop :=
  ∀ (b : M) (i j : Fin n), ContMDiffOn (𝓡∂ n) 𝓘(ℝ) ∞
    (fun x => chartMatrix b x (G x) i j) (chartAt (EuclideanHalfSpace n) b).source

def SmoothPath (G : ℝ → M → MetricMatrix n) : Prop :=
  ∀ (b : M) (i j : Fin n), ContMDiffOn ((𝓘(ℝ)).prod (𝓡∂ n)) 𝓘(ℝ) ∞
    (fun z : ℝ × M => chartMatrix b z.2 (G z.1 z.2) i j)
    (univ ×ˢ (chartAt (EuclideanHalfSpace n) b).source)

end Smoothness

def evaluate (G : MetricMatrix n) (u v : ModelVector n) : ℝ :=
  (fun i => u i) ⬝ᵥ (G *ᵥ fun i => v i)

/-- The half-space is given by `0 ≤ x 0`; hence a boundary-tangent vector
has first component zero and an outward-pointing vector has it negative. -/
def OutwardUnitNormal (G : MetricMatrix n) (N : ModelVector n) : Prop :=
  N 0 < 0 ∧ evaluate G N N = 1 ∧
    ∀ v : ModelVector n, v 0 = 0 → evaluate G N v = 0

def relativeVolume [MeasurableSpace M] (μ : Measure M) (G K : M → MetricMatrix n) : ℝ :=
  ∫ x, Real.sqrt ((K x).det / (G x).det) ∂μ

theorem main :
    ∀ [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ n) ∞ M]
      [MeasurableSpace M] [BorelSpace M] (hn : 2 ≤ n) (μ : Measure M) [IsFiniteMeasure μ]
      (G H : M → MetricMatrix n) (N : M → ModelVector n)
      (hG : SmoothField G) (hH : SmoothField H) (hpos : ∀ x, (G x).PosDef)
      (hsym : ∀ x, (H x)ᵀ = H x)
      (hnormal : ∀ x ∈ (𝓡∂ n).boundary M, OutwardUnitNormal (G x) (N x))
      (hmixed : ∀ x ∈ (𝓡∂ n).boundary M, ∀ v : ModelVector n,
        v 0 = 0 → evaluate (H x) (N x) v = 0)
      (htrace : (∫ x, Matrix.trace ((G x)⁻¹ * H x) ∂μ) = 0),
    ∃ K D : ℝ → M → MetricMatrix n, ∃ normal : ℝ → M → ModelVector n,
      SmoothPath K ∧ (∀ t x, (K t x).PosDef) ∧
      K 0 = G ∧ D 0 = H ∧
      (∀ t x i j, HasDerivAt (fun r : ℝ => K r x i j) (D t x i j) t) ∧
      (∀ t, relativeVolume μ G (K t) = relativeVolume μ G G) ∧
      (∀ t (x : M), x ∈ (𝓡∂ n).boundary M →
        OutwardUnitNormal (K t x) (normal t x) ∧
          ∀ v : ModelVector n, v 0 = 0 → evaluate (D t x) (normal t x) v = 0) := by
  sorry

end OMA.S_mo_446373
