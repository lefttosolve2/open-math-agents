import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# A sufficient criterion at once for every CAT curvature parameter
Source: https://mathoverflow.net/questions/410078

Here is one answer to the request for conditions. Suppose the topology
admits a compatible metric with the four-point inequality below and
the intermediate-distance property (just existence of individual
points, no a priori choice of continuous segments). For instance a
star with countably many arms of arbitrary lengths with the path metric
has these properties. Completeness can be retained if imposed on the
starting metric. Neither local compactness nor a dimension bound is
needed. We prove that this metric works for all three signs of κ.

In fact the resulting segments are unique and isometric. For any two
sides of a triangle and any comparison triangle in ANY metric space
the two corresponding points satisfy the comparison inequality. Take
the comparison space to be the simply connected constant curvature
surface Mκ and restrict to perimeters <2π/√κ if κ>0. Points on the
same side already have the required distances by isometry. This is
a sufficient class, without claiming a topological classification.
-/

open Set
namespace OMA.S_mo_410078

def between {X : Type} [MetricSpace X] (x y p : X) :=
  dist x p + dist p y = dist x y

theorem main : ∀ {X : Type} [MetricSpace X],
    (∀ a b c d : X, dist a b + dist c d ≤
      max (dist a c + dist b d) (dist a d + dist b c)) →
    (∀ x y : X, ∀ t ∈ Icc 0 (dist x y), ∃ p, between x y p ∧ dist x p = t) →
    (∀ x y : X, ∃! γ : Icc (0:ℝ) (dist x y) → X, Isometry γ ∧
      γ ⟨0,left_mem_Icc.mpr dist_nonneg⟩ = x ∧
      γ ⟨dist x y,right_mem_Icc.mpr dist_nonneg⟩ = y) ∧
    ∀ x y z p q : X, between x y p → between x z q →
      ∀ {Y : Type} [MetricSpace Y] (a b c u v : Y),
        dist a b = dist x y → dist a c = dist x z → dist b c = dist y z →
        between a b u → between a c v → dist a u = dist x p →
        dist a v = dist x q → dist p q ≤ dist u v := by
  sorry

end OMA.S_mo_410078
