import Mathlib
/-! # Metric projection on CAT(0) tangent cone
https://mathoverflow.net/questions/349164 -/
namespace OMA.S_mo_349164
abbrev Plane := EuclideanSpace ℝ (Fin 2)
noncomputable def pairing {X : Type*} [MetricSpace X] (o a b : X) : ℝ :=
  (dist a o ^ 2 + dist b o ^ 2 - dist a b ^ 2) / 2
/-- Squared-distance comparison along every constant-speed segment. -/
def Comparison (X : Type*) [MetricSpace X] : Prop := ∀ a b c z : X, ∀ t : ℝ,
  0 ≤ t → t ≤ 1 → dist a z = t * dist a b → dist z b = (1-t) * dist a b →
  dist c z ^ 2 ≤ (1-t) * dist c a ^ 2 + t * dist c b ^ 2 - t*(1-t)* dist a b ^ 2
/-- The metric cone cosine law on rays of the flat based at its origin. -/
def ConeLaw {X : Type*} [MetricSpace X] (F : Plane → X) : Prop := ∀ (v : X) (h : Plane),
  ∃ θ : ℝ, ∀ t : ℝ, 0 ≤ t → dist v (F (t • h)) ^ 2 = dist v (F 0) ^ 2 +
    (t * ‖h‖)^2 - 2 * dist v (F 0) * t * ‖h‖ * Real.cos θ
/-- In fact only CAT(0) comparison and the cone distance formula on the flat are needed. -/
theorem main : ∀ (X : Type*) [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X],
  Comparison X → ∀ F : Plane → X, Isometry F → ConeLaw F → ∀ (v : X) (p h : Plane),
  (∀ q, dist v (F p) ≤ dist v (F q)) → pairing (F 0) (F h) v ≤ pairing (F 0) (F h) (F p) := by sorry
end OMA.S_mo_349164
