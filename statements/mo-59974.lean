import Mathlib

/-!
# Closed group and Lie algebra coinvariant relations

MathOverflow 59974, first question.
https://mathoverflow.net/questions/59974

For the unipotent radical of a real parabolic, the exponential is surjective and
the infinitesimal action is the derivative along its one-parameter subgroups.
We use these data directly. The argument works on any real or complex Hausdorff
locally convex representation space, including the Fréchet spaces in the question.
-/

namespace OMA.S_mo_59974

open Filter Set
open scoped Topology

theorem main :
    ∀ (𝕜 N ι V : Type*) [RCLike 𝕜] [Group N]
      [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V]
      [Module 𝕜 V] [ContinuousSMul 𝕜 V] [Module ℝ V] [IsScalarTower ℝ 𝕜 V]
      [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
      (ρ : N →* (V →L[𝕜] V)) (exp : ι → Multiplicative ℝ →* N)
      (D : ι → V → V),
      Function.Surjective (fun X => exp X (Multiplicative.ofAdd 1)) →
      (∀ X v, Tendsto
        (fun t : ℝ => t⁻¹ • (ρ (exp X (Multiplicative.ofAdd t)) v - v))
        (𝓝[≠] 0) (𝓝 (D X v))) →
      (Submodule.span 𝕜 {z : V | ∃ X v, z = D X v}).topologicalClosure =
        (Submodule.span 𝕜 {z : V | ∃ g v, z = ρ g v - v}).topologicalClosure := by
  sorry

end OMA.S_mo_59974
