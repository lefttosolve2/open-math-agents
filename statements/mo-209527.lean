import Mathlib

/-!
# The rank-one fixed-point displacement bound

MathOverflow 209527, rank-one assertion in the question and equality in answer 209548.
https://mathoverflow.net/questions/209527

A rank-one Bruhat–Tits building is a metric tree. The proof uses two
properties of metric trees: midpoints and the four-point inequality.
An element in a compact subgroup has a nearest fixed point at exactly
half the displacement of the given point.
-/

namespace OMA.S_mo_209527

def IsRealTreeMetric (X : Type) [MetricSpace X] : Prop :=
  (∀ a b : X, ∃ m : X,
    dist m a = dist a b / 2 ∧ dist m b = dist a b / 2) ∧
  (∀ a b c d : X, dist a b + dist c d ≤
    max (dist a c + dist b d) (dist a d + dist b c))

theorem main : ∀ (G X : Type) [Group G] [TopologicalSpace G] [MetricSpace X]
    [MulAction G X] [ContinuousSMul G X], IsRealTreeMetric X →
    (∀ g : G, Isometry fun x : X => g • x) →
    ∀ (g : G) (K : Subgroup G), IsCompact (K : Set G) → g ∈ K →
    ∀ x : X, ∃ z : X, g • z = z ∧ dist z x = dist x (g • x) / 2 ∧
      ∀ w : X, g • w = w → dist z x ≤ dist w x := by
  sorry

end OMA.S_mo_209527
