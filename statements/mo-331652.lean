import Mathlib

/-!
# Strong convergence of support projections in noncommutative Lᵖ

Source: https://mathoverflow.net/questions/331652

The result applies to trace-measurable operators, so it also applies to elements of
noncommutative Lᵖ. We use the underlying real Hilbert space of the concrete complex
representation. Its inner product is the real part of the complex inner product.
Orthogonal projections onto complex subspaces are unchanged by this restriction of
scalars. Weak convergence for the complex inner product tests both a vector and its
multiple by the imaginary unit in the real inner product.

Only the restriction of the trace to projections is needed. Countable join
subadditivity follows from normality and the projection dimension formula. The
estimate for the dimension lost on intersecting with a projection follows because
that loss is Murray–von Neumann equivalent to a subprojection of its complement.

Measure convergence is expressed in its projection-neighborhood form. The cut can
be taken inside the common domain: intersect a spectral cut of the difference with
domain cuts for the two operators, using join subadditivity on the complements.
-/

namespace OMA.S_mo_331652

open Filter
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

abbrev ProjectionSpace := ClosedSubmodule ℝ H

/-- The closed range of the complementary orthogonal projection. -/
def complement (P : ProjectionSpace H) : ProjectionSpace H :=
  Pᗮ

/-- The orthogonal projector onto a closed subspace. -/
def project (P : ProjectionSpace H) : H →L[ℝ] H :=
  P.toSubmodule.starProjection

/-- The properties of the restriction of a faithful normal trace to projections. -/
structure ProjectionTrace where
  belongs : ProjectionSpace H → Prop
  trace : ProjectionSpace H → ℝ≥0∞
  complement_mem : ∀ P, belongs P → belongs (complement H P)
  inf_mem : ∀ P Q, belongs P → belongs Q → belongs (P ⊓ Q)
  iSup_mem : ∀ P : ℕ → ProjectionSpace H, (∀ n, belongs (P n)) → belongs (⨆ n, P n)
  iInf_mem : ∀ P : ℕ → ProjectionSpace H, (∀ n, belongs (P n)) → belongs (⨅ n, P n)
  faithful : ∀ P, belongs P → trace P = 0 → P = ⊥
  monotone : ∀ P Q, belongs P → belongs Q → P ≤ Q → trace P ≤ trace Q
  trace_iSup_le : ∀ P : ℕ → ProjectionSpace H, (∀ n, belongs (P n)) →
    trace (⨆ n, P n) ≤ ∑' n, trace (P n)
  trace_inf_loss : ∀ P Q, belongs P → belongs Q →
    trace (P ⊓ complement H (P ⊓ Q)) ≤ trace (complement H Q)

/-- A positive self-adjoint operator with the domain on which it acts. -/
structure PositiveOperator where
  domain : Submodule ℝ H
  dense_domain : Dense (domain : Set H)
  action : domain →ₗ[ℝ] H
  symmetric : ∀ v w : domain, ⟪action v, (w : H)⟫ = ⟪(v : H), action w⟫
  positive : ∀ v : domain, 0 ≤ ⟪action v, (v : H)⟫
  selfAdjoint : ∀ v w : H, (∀ u : domain, ⟪action u, v⟫ = ⟪(u : H), w⟫) →
    ∃ hv : v ∈ domain, action ⟨v, hv⟩ = w

/-- The support is the projection onto the closure of the operator range. -/
def support (A : PositiveOperator H) : ProjectionSpace H :=
  A.action.range.closure

/-- A trace-measurable affiliated operator has domain cuts of arbitrarily small defect. -/
def Measurable (T : ProjectionTrace H) (A : PositiveOperator H) : Prop :=
  T.belongs (support H A) ∧
    ∀ δ : ℝ≥0∞, 0 < δ → ∃ E : ProjectionSpace H, T.belongs E ∧
      T.trace (complement H E) ≤ δ ∧ E.toSubmodule ≤ A.domain

/-- The positive order on the common domain of the two operators. -/
def OperatorLE (B A : PositiveOperator H) : Prop :=
  ∀ (v : H) (ha : v ∈ A.domain) (hb : v ∈ B.domain),
    ⟪B.action ⟨v, hb⟩, v⟫ ≤ ⟪A.action ⟨v, ha⟩, v⟫

/-- The common-domain projection neighborhoods for convergence in trace measure. -/
def ConvergesInMeasure (T : ProjectionTrace H) (A : PositiveOperator H)
    (B : ℕ → PositiveOperator H) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ n in atTop,
    ∃ (E : ProjectionSpace H) (ha : E.toSubmodule ≤ A.domain)
      (hb : E.toSubmodule ≤ (B n).domain),
      T.belongs E ∧ T.trace (complement H E) ≤ δ ∧
        ∀ (v : H) (hv : v ∈ E),
          ‖A.action ⟨v, ha hv⟩ - (B n).action ⟨v, hb hv⟩‖ ≤ ε * ‖v‖

/-- The support projections converge strongly, weakly, and σ-strongly. -/
theorem main :
    ∀ (T : ProjectionTrace H) (A : PositiveOperator H) (B : ℕ → PositiveOperator H),
      Measurable H T A → (∀ n, Measurable H T (B n)) →
      (∀ n, OperatorLE H (B n) A) → ConvergesInMeasure H T A B →
      (∀ v : H, Tendsto (fun n => project H (support H (B n)) v) atTop
        (𝓝 (project H (support H A) v))) ∧
      (∀ v w : H, Tendsto (fun n => ⟪project H (support H (B n)) v, w⟫) atTop
        (𝓝 ⟪project H (support H A) v, w⟫)) ∧
      (∀ v : ℕ → H, Summable (fun j => ‖v j‖ ^ 2) →
        Tendsto (fun n => ∑' j, ‖project H (support H (B n)) (v j) -
          project H (support H A) (v j)‖ ^ 2) atTop (𝓝 0)) := by sorry

end

end OMA.S_mo_331652
