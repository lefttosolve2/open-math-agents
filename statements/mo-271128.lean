import Mathlib

/-!
# Is each completely minimal topological group minimal?

Source: https://mathoverflow.net/questions/271128 (Taras Banakh, CC BY-SA 3.0).
Credit: @jeremyfo

The source: a topological group `G` is called
* minimal if it admits no strictly weaker Hausdorff group topology;
* completely minimal if it is Raikov-complete in each weaker Hausdorff group topology.
Problem. Is each completely minimal topological group minimal?

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* Topological groups are Hausdorff, as the two definitions presuppose.
* A weaker topology is a coarser one, the topology itself included (the source notes that a
  completely minimal group is Raikov-complete). In Mathlib's order on topologies the coarser
  topology is the larger one, hence `t ≤ t'`.
* Raikov-complete means complete in the two-sided uniformity of the group. It is stated with
  filters: a filter `F` is Cauchy for the two-sided uniformity when for every neighbourhood
  `U` of `1` there is `A ∈ F` with `x⁻¹ * y ∈ U` and `x * y⁻¹ ∈ U` for all `x, y ∈ A`.
-/

namespace OMA.S_mo_271128

universe u

/-- `t` is a Hausdorff group topology on `G`. -/
def IsHausdorffGroupTopology {G : Type u} [Group G] (t : TopologicalSpace G) : Prop :=
  @IsTopologicalGroup G t _ ∧ @T2Space G t

/-- The group `G` with the topology `t` is Raikov-complete: every filter which is Cauchy for
the two-sided uniformity converges. -/
def IsRaikovComplete {G : Type u} [Group G] (t : TopologicalSpace G) : Prop :=
  ∀ F : Filter G, F.NeBot →
    (∀ U ∈ @nhds G t 1, ∃ A ∈ F, ∀ x ∈ A, ∀ y ∈ A, x⁻¹ * y ∈ U ∧ x * y⁻¹ ∈ U) →
    ∃ x : G, F ≤ @nhds G t x

/-- Minimal: there is no strictly coarser Hausdorff group topology. -/
def IsMinimal {G : Type u} [Group G] (t : TopologicalSpace G) : Prop :=
  ∀ t' : TopologicalSpace G, IsHausdorffGroupTopology t' → t ≤ t' → t' = t

/-- Completely minimal: the group is Raikov-complete in each coarser Hausdorff group
topology. -/
def IsCompletelyMinimal {G : Type u} [Group G] (t : TopologicalSpace G) : Prop :=
  ∀ t' : TopologicalSpace G, IsHausdorffGroupTopology t' → t ≤ t' → IsRaikovComplete t'

theorem main :
    ∀ (G : Type u) [Group G] (t : TopologicalSpace G),
      IsHausdorffGroupTopology t → IsCompletelyMinimal t → IsMinimal t := by
  sorry

end OMA.S_mo_271128
