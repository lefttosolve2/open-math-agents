import Mathlib

/-!
# Convergence of convex combinations in topological vector spaces

Source: https://mathoverflow.net/questions/219186

This states Marcel Schmidt's question for general topological vector spaces.
The example of local convergence in measure motivates that question.
-/

namespace OMA.S_mo_219186

open Filter
open scoped BigOperators Topology

universe u v

/-- Does every convergent net have a subnet whose finite convex combinations of tails
converge to the same limit for every choice of the combinations? The subnet is indexed
by a nonempty directed preorder, with an order-preserving, eventually cofinal map. -/
theorem main :
    ∀ (V : Type v) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
      [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
      (I : Type u) [Preorder I] [Nonempty I] [IsDirectedOrder I]
      (x : I → V) (a : V), Tendsto x atTop (𝓝 a) →
      ∃ (J : Type u) (order : Preorder J) (φ : J → I),
        letI := order
        Nonempty J ∧ IsDirectedOrder J ∧ Monotone φ ∧ Tendsto φ atTop atTop ∧
          ∀ (support : J → Finset J) (weight : J → J → ℝ),
            (∀ i j, j ∈ support i → i ≤ j ∧ 0 ≤ weight i j) →
            (∀ i, ∑ j ∈ support i, weight i j = 1) →
            Tendsto (fun i => ∑ j ∈ support i, weight i j • x (φ j)) atTop (𝓝 a) := by
  sorry

end OMA.S_mo_219186
