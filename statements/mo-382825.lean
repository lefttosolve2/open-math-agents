import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Does every compact abelian group contain a Kronecker set generating a dense subgroup?

Source: https://mathoverflow.net/questions/382825
Credit: @gawydion

Let `G` be a compact metrizable abelian topological group with infinite exponent. A subset
`K ⊆ G` is a Kronecker set if for every continuous function `f : K → S¹` and every `ε > 0`,
there exists a continuous character `χ : G → S¹` such that `|f(x) - χ(x)| < ε` for all `x ∈ K`.
The question asks whether every such group contains a Kronecker set generating a dense subgroup.
-/

namespace OMA.S_mo_382825

/-- A group `G` has infinite exponent if no positive integer kills every element of `G`. -/
def HasInfiniteExponent (G : Type) [CommGroup G] : Prop :=
  ∀ n : ℕ, 0 < n → ∃ g : G, g ^ n ≠ 1

/-- A subset `K` of a topological abelian group `G` is a Kronecker set if every continuous
map `K → Circle` can be uniformly approximated on `K` by continuous characters `G →* Circle`. -/
def IsKroneckerSet {G : Type} [CommGroup G] [TopologicalSpace G] (K : Set G) : Prop :=
  ∀ (f : K → Circle), Continuous f → ∀ ε : ℝ, 0 < ε →
    ∃ χ : G →* Circle, Continuous χ ∧
      ∀ x : K, ‖(f x : ℂ) - (χ x.1 : ℂ)‖ < ε

theorem main :
    ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [TopologicalSpace.MetrizableSpace G],
      HasInfiniteExponent G →
      ∃ K : Set G,
        IsKroneckerSet K ∧ Dense (Subgroup.closure K : Set G) := by
  sorry

end OMA.S_mo_382825
