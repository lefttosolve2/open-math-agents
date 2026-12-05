import Mathlib

/-! # Semiconcavity estimate for the squared distance on a compact Riemannian manifold
https://mathoverflow.net/questions/389433

Metric formulation of the extension step: a constant-speed geodesic is locally
minimizing at that speed. The given comparison is assumed only on minimizing segments.
-/
namespace OMA.S_mo_389433
open Set

def Minimizes {M : Type*} [MetricSpace M] (g : ℝ → M) (v a b : ℝ) : Prop :=
  ∀ s ∈ Icc a b, ∀ u ∈ Icc a b, dist (g s) (g u) = v * |s-u|

theorem main : ∀ (M : Type*) [MetricSpace M] [CompactSpace M] (C : ℝ), 0 < C →
    (∀ (x : M) (g : ℝ → M) (v a b : ℝ), 0 ≤ v → a ≤ b → Minimizes g v a b →
      ∀ t ∈ Icc (0 : ℝ) 1, (1-t)*dist x (g a)^2 + t*dist x (g b)^2 -
        C*t*(1-t)*dist (g a) (g b)^2 ≤ dist x (g ((1-t)*a+t*b))^2) →
    ∀ (x : M) (g : ℝ → M) (v : ℝ), 0 ≤ v → ContinuousOn g (Icc 0 1) →
      (∀ s ∈ Ioo (0 : ℝ) 1, ∃ r > 0, Minimizes g v (s-r) (s+r)) →
      ∀ t ∈ Icc (0 : ℝ) 1, (1-t)*dist x (g 0)^2 + t*dist x (g 1)^2 -
        C*t*(1-t)*v^2 ≤ dist x (g t)^2 := by sorry
end OMA.S_mo_389433
