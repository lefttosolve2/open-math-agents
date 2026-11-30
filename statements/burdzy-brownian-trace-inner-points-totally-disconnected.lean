import Mathlib

namespace OMA.S_burdzy_brownian_trace_inner_points_totally_disconnected

open scoped NNReal
open MeasureTheory ProbabilityTheory Topology

/-- A planar Brownian motion: both coordinate processes are Brownian motions
whose full path sigma-algebras are mutually independent. -/
def IsPlanarBrownian {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℝ × ℝ) (P : Measure Ω) : Prop :=
  IsBrownianReal (fun t ω => (X t ω).1) P ∧
    IsBrownianReal (fun t ω => (X t ω).2) P ∧
    iIndep
      ![MeasurableSpace.comap (fun ω t => (X t ω).1) inferInstance,
        MeasurableSpace.comap (fun ω t => (X t ω).2) inferInstance] P

/-- The trace of a path over the unit time interval. -/
def traceOf {Ω : Type*} (X : ℝ≥0 → Ω → ℝ × ℝ) (ω : Ω) : Set (ℝ × ℝ) :=
  Set.range (fun t : Subtype (fun x : ℝ≥0 => x ≤ 1) => X t.val ω)

/-- The part of a trace that lies on the boundary of no complementary component. -/
def K {Ω : Type*} (X : ℝ≥0 → Ω → ℝ × ℝ) (ω : Ω) : Set (ℝ × ℝ) :=
  traceOf X ω \
    ⋃ x : ↥(traceOf X ω)ᶜ,
      frontier (Set.image (fun p : ↥(traceOf X ω)ᶜ => (p : ℝ × ℝ)) (connectedComponent x))

theorem main :
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ × ℝ),
      IsPlanarBrownian X P → ∀ᵐ ω ∂P, IsTotallyDisconnected (K X ω) := by sorry

end OMA.S_burdzy_brownian_trace_inner_points_totally_disconnected
