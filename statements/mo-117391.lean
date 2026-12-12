import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Rotations alone do not realize pointed smooth convergence
Source: https://mathoverflow.net/questions/117391

The polar-coordinate suggestion at https://mathoverflow.net/a/117474
still requires a choice of radial parameter. In fixed Cartesian
coordinates on ℝⁿ take g_j=(j+1)² g_Eucl. Each metric is rotationally
invariant, complete, flat with infinite injectivity radius, and has
scalar curvature maximal at 0. We exhibit global origin-preserving
linear diffeomorphisms giving exactly the Euclidean pullback for every
index. Yet NO sequence of rotations gives even pointwise convergence
of a metric component at the basepoint, even after subselection.
This distinguishes symmetry of the limit from the restriction on the
maps asked about. The example itself has rotationally symmetric limit.

For the added scalar curvature question we also record the preservation
of a maximum at the marked origin under pointed smooth convergence.
Apply the last clause to the pulled-back scalar curvatures (arbitrary
values outside the charts). Each comparison is eventually valid by
exhaustion. The argument does require the maximizer to be marked.
-/

open Filter Topology
open scoped RealInnerProductSpace
namespace OMA.S_mo_117391

noncomputable def scale (j : ℕ) : ℝ := j+1

noncomputable def metric {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (j : ℕ) (u v : E) := (scale j)^2 * ⟪u,v⟫

theorem main : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    (∀ j, ∃ F : E ≃L[ℝ] E, F 0 = 0 ∧ ∀ u v, metric j (F u) (F v) = ⟪u,v⟫) ∧
    (∀ j (R : E ≃ₗᵢ[ℝ] E) (u v : E), metric j (R u) (R v) = metric j u v) ∧
    (∀ (R : ℕ → E ≃ₗᵢ[ℝ] E) (φ : ℕ → ℕ), StrictMono φ →
      ∀ v : E, v ≠ 0 → Tendsto (fun j => metric (φ j) (R j v) (R j v)) atTop atTop)) ∧
    ∀ {X : Type} (o : X) (s : ℕ → X → ℝ) (r : X → ℝ),
      (∀ x, Tendsto (fun j => s j x) atTop (𝓝 (r x))) →
      (∀ x, ∀ᶠ j in atTop, s j x ≤ s j o) → ∀ x, r x ≤ r o := by
  sorry

end OMA.S_mo_117391
