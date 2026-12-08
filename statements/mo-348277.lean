import Mathlib

/-!
# Does every locally convex space with a Schauder basis have the approximation property?

Source: https://mathoverflow.net/questions/348277
Credit: @bufoproover

A Schauder basis implies the approximation property in Banach spaces, and the
same implication holds in Fréchet spaces. The source asks whether the barrelled
case has been considered in the literature. Its main question is whether there
exists a locally convex space with a Schauder basis but without the
approximation property.

Spaces are Hausdorff topological vector spaces over the real or complex field.
Local convexity is expressed by requiring that a family of seminorms induce the
topology. A Schauder basis is a sequence `b` indexed by the natural numbers
starting at zero, with continuous linear coordinate functionals `c`. The
functionals satisfy `c i (b j) = 1` for `i = j` and `0` otherwise. For every
`x`, the partial sums of `c i x • b i` over `0 ≤ i < n` converge to `x` in
the topology of the space as `n` tends to infinity.

A set is precompact if it is totally bounded for the uniformity of the additive
group. The approximation property means that for every precompact set `K` and
every neighborhood `U` of zero, there is a continuous linear endomorphism `T`
with finite-dimensional range such that `T x - x ∈ U` for every `x ∈ K`.
A solution to the existence question is a space with such a basis and a
precompact set and zero neighborhood for which no such endomorphism works.
-/

namespace OMA.S_mo_348277

def HasSchauderBasis (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] : Prop :=
  ∃ (b : ℕ → E) (c : ℕ → (E →L[𝕜] 𝕜)),
    (∀ i j, c i (b j) = if i = j then 1 else 0) ∧
    ∀ x : E, Filter.Tendsto
      (fun n : ℕ => (Finset.range n).sum (fun i => c i x • b i))
      Filter.atTop (nhds x)

def HasApproximationProperty (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [UniformSpace E] : Prop :=
  ∀ K : Set E, TotallyBounded K →
    ∀ U : Set E, U ∈ nhds (0 : E) →
      ∃ T : E →L[𝕜] E, FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap) ∧
        ∀ x ∈ K, T x - x ∈ U

theorem main :
    ∃ (𝕜 : Type) (_ : RCLike 𝕜) (E : Type*) (_ : AddCommGroup E)
      (_ : Module 𝕜 E) (_ : UniformSpace E),
      IsUniformAddGroup E ∧ ContinuousSMul 𝕜 E ∧ T2Space E ∧
      PolynormableSpace 𝕜 E ∧ HasSchauderBasis 𝕜 E ∧
      ¬ HasApproximationProperty 𝕜 E := by
  sorry

end OMA.S_mo_348277
