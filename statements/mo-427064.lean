import Mathlib

/-!
# Naturality of the geodesic spray

Source: https://mathoverflow.net/questions/427064
Credit: @treybeathard-jpg

The literal input is a metric 1-jet at a point, whereas a spray also takes a
tangent vector at that point. In coordinates the literal output in TTM is a
triple (velocity, horizontal component, vertical component). The corrected
input is the fiber product of the metric jet bundle and TM over M and the
output lies in TTM above the supplied velocity. A local diffeomorphism
transports covectors using the inverse differential and is represented at the
point by its invertible first derivative L and symmetric second derivative H.
The tangent lift acts on the latter two components by
(P,Q) ↦ (LP,LQ+H(v,P)).

The statement gives the coordinate-jet formulation at every point and in
every finite dimension. A nondegenerate symmetric metric 1-jet is represented
by its value and its Christoffel coefficients. The metric derivative is
recovered in the first clause. Differentiating the pullback identity for the
metric gives the raw coordinate rule in the second clause. The third clause
realizes every allowed coordinate-change jet by a local map with a twice
differentiable inverse. Translations identify all base points of a chart.

The literal natural map vanishes on nondegenerate metric jets. For the
corrected map, positive degree-two spray homogeneity scales the horizontal and
vertical components by a and a² respectively. The classification allows a
scalar for each isometry class of nondegenerate metrics, or equivalently for
each signature by Sylvester's law of inertia. Requiring the horizontal
component to equal the input vector gives the normalized geodesic spray.
Twice continuous differentiability in the velocity, including zero, suffices
for the classification. The last clause uses dimension one, with the metric
derivative and input velocity both equal to one. It shows that even a
continuous extension of the normalized vertical component across a degenerate
metric jet is impossible.
-/

namespace OMA.S_mo_427064

open Set Module
open scoped ContDiff

abbrev ConnectionCoefficients (E : Type*) [AddCommGroup E] [Module ℝ E] :=
  E →ₗ[ℝ] E →ₗ[ℝ] E

structure MetricJet (E : Type*) [AddCommGroup E] [Module ℝ E] where
  metric : LinearMap.BilinForm ℝ E
  symmetric : metric.IsSymm
  nondegenerate : metric.Nondegenerate
  christoffel : ConnectionCoefficients E
  christoffel_symmetric : ∀ v w, christoffel v w = christoffel w v

section Coordinates

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def MetricCongruence (J K : MetricJet E) (L : E ≃ₗ[ℝ] E) : Prop :=
  ∀ v w, K.metric (L v) (L w) = J.metric v w

def JetChange (J K : MetricJet E) (L : E ≃ₗ[ℝ] E) (H : ConnectionCoefficients E) : Prop :=
  (∀ v w, H v w = H w v) ∧ MetricCongruence J K L ∧
    ∀ v w, K.christoffel (L v) (L w) = L (J.christoffel v w) - H v w

def BareNatural (f : MetricJet E → E × E × E) : Prop :=
  ∀ J K L H, JetChange J K L H →
    f K = (L (f J).1, L (f J).2.1, L (f J).2.2 + H (f J).1 (f J).2.1)

def SprayNatural (f : MetricJet E → E → E × E) : Prop :=
  ∀ J K L H, JetChange J K L H → ∀ v,
    f K (L v) = (L (f J v).1, L (f J v).2 + H v (f J v).1)

def SprayHomogeneous (f : MetricJet E → E → E × E) : Prop :=
  ∀ J v (a : ℝ), 0 < a → f J (a • v) = (a • (f J v).1, a ^ 2 • (f J v).2)

def MetricInvariant (c : MetricJet E → ℝ) : Prop :=
  ∀ J K L, MetricCongruence J K L → c J = c K

/-- Directional derivative of the metric represented by this connection jet. -/
def metricDerivative (J : MetricJet E) (u v w : E) : ℝ :=
  J.metric (J.christoffel u v) w + J.metric (J.christoffel u w) v

end Coordinates

theorem main :
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    (∀ (B : LinearMap.BilinForm ℝ E), B.Nondegenerate →
      ∀ (D : E →ₗ[ℝ] LinearMap.BilinForm ℝ E), (∀ u, (D u).IsSymm) →
        ∃! G : ConnectionCoefficients E,
          (∀ v w, G v w = G w v) ∧ ∀ u v w, D u v w = B (G u v) w + B (G u w) v) ∧
    (∀ (J K : MetricJet E) (L : E ≃ₗ[ℝ] E) (H : ConnectionCoefficients E),
      (∀ u v, H u v = H v u) → MetricCongruence J K L →
      ((∀ u v w, metricDerivative K (L u) (L v) (L w) =
        metricDerivative J u v w - K.metric (H u v) (L w) - K.metric (H u w) (L v)) ↔
        JetChange J K L H)) ∧
    (∀ (L : E ≃ₗ[ℝ] E) (H : ConnectionCoefficients E), (∀ u v, H u v = H v u) →
      ∃ e : OpenPartialHomeomorph E E,
        (0 : E) ∈ e.source ∧ e 0 = 0 ∧ ContDiff ℝ 2 e ∧ ContDiffAt ℝ 2 e.symm 0 ∧
          ∀ x y, fderiv ℝ e x y = L y + H x y) ∧
    (∀ f : MetricJet E → E × E × E, BareNatural f → ∀ J, f J = (0, 0, 0)) ∧
    (∀ f : MetricJet E → E → E × E,
      (SprayNatural f ∧ SprayHomogeneous f ∧ ∀ J, ContDiff ℝ 2 (f J)) ↔
        ∃ c : MetricJet E → ℝ, MetricInvariant c ∧
          ∀ J v, f J v = (c J • v, -(c J • J.christoffel v v))) ∧
    (∀ f : MetricJet E → E → E × E,
      (SprayNatural f ∧ SprayHomogeneous f ∧ (∀ J, ContDiff ℝ 2 (f J)) ∧
        ∀ J v, (f J v).1 = v) ↔ ∀ J v, f J v = (v, -J.christoffel v v)) ∧
    (¬ ∃ f : ℝ × ℝ → ℝ, ContinuousAt f (0, 1) ∧
      ∀ g : ℝ, 0 < g → f (g, 1) = -(2 * g)⁻¹) := by
  sorry

end OMA.S_mo_427064
