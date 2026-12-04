import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
Source: https://mathoverflow.net/questions/264146

For a compact totally disconnected Hausdorff space, every local homeomorphism
germ at a point moving that point is realized by a global involution on some
open neighborhood. In particular local equivalence classes are global orbits.
-/
namespace OMA.S_mo_264146
theorem main : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] (e : OpenPartialHomeomorph X X) (x : X),
    x ∈ e.source → x ≠ e x → ∃ (g : X ≃ₜ X) (U : Set X), IsClopen U ∧ x ∈ U ∧
      U ⊆ e.source ∧ Set.EqOn g e U ∧ Function.Involutive g := by
  sorry
end OMA.S_mo_264146
