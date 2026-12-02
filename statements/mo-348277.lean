import Mathlib
/-! # Approximation by Schauder projections in barrelled locally convex spaces
https://mathoverflow.net/questions/348277 -/
namespace OMA.S_mo_348277
open Filter Topology
noncomputable def proj {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (b : ℕ → E) (c : ℕ → E →L[ℝ] ℝ) (n : ℕ) : E →L[ℝ] E :=
  ∑ i ∈ Finset.range n, (c i).smulRight (b i)
theorem main : ∀ (E : Type*) [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [LocallyConvexSpace ℝ E]
    [BarrelledSpace ℝ E] (ι : Type*) (p : SeminormFamily ℝ E ι) (_ : WithSeminorms p) (b : ℕ → E) (c : ℕ → E →L[ℝ] ℝ),
    (∀ i j, c i (b j) = if i = j then 1 else 0) →
    (∀ x, Tendsto (fun n => proj b c n x) atTop (𝓝 x)) →
    ∀ K : Set E, IsCompact K → TendstoUniformlyOn (fun n x => proj b c n x) id atTop K := by sorry
end OMA.S_mo_348277
