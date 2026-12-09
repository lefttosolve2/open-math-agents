import Mathlib

/-!
# Paracompactness and inner product on vector bundles

Source: https://mathoverflow.net/questions/149138
Credit: @SirMacke

Let `X` be a Hausdorff topological space. Every vector bundle on `X` possesses a continuous inner
product provided `X` is paracompact. Is the converse true? Namely, if `X` is a Hausdorff space
such that every vector bundle on `X` has a continuous inner product, is `X` paracompact?

We state the affirmative answer.

Conventions.
* "Vector bundle" = real topological vector bundle of finite rank: `[FiberBundle F E]`,
  `[VectorBundle ℝ F E]` with a finite-dimensional model fiber `F`. Mathlib bundles have constant
  rank; this loses nothing, since the rank of any vector bundle is locally constant, so `X` splits
  into clopen pieces `X_k` of constant rank `k`, and a bundle on `X_k` extends to a rank-`k`
  bundle on `X` (add the trivial bundle on the complement). Complex bundles with hermitian metrics
  give the same question (realify, and average a real metric over multiplication by `i`).
* "Continuous inner product" = Mathlib's `Bundle.ContinuousRiemannianMetric F E`: a family of
  symmetric positive definite continuous bilinear forms on the fibers, varying continuously in
  the base point (as a section of the bundle of bilinear forms).
-/

namespace OMA.S_mo_149138

open Bundle

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X],
      (∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        (E : X → Type) [TopologicalSpace (TotalSpace F E)]
        [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
        [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousConstSMul ℝ (E x)]
        [FiberBundle F E] [VectorBundle ℝ F E],
        Nonempty (ContinuousRiemannianMetric F E)) →
      ParacompactSpace X := by
  sorry

end OMA.S_mo_149138
