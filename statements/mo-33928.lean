import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Bases

/-!
# A question about connected inner limiting sets

Source: https://mathoverflow.net/questions/33928
Credit: @gawydion

Let `M` be a finite-dimensional Euclidean space or an infinite-dimensional separable real
Banach space (collectively, any separable real Banach space). An inner limiting subset of `M`
is a `G_delta`-set (countable intersection of open subsets). The question asks whether every
infinite connected `G_delta` subset `S ⊆ M` contains an infinite connected proper subset `H ⊂ S`
and a point `p ∈ S` that is not a limit point of `H`.
-/

namespace OMA.S_mo_33928

theorem main :
    ∀ (M : Type) [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]
      [TopologicalSpace.SeparableSpace M] (S : Set M),
      S.Infinite →
      IsConnected S →
      IsGδ S →
      ∃ (H : Set M) (p : M),
        H ⊂ S ∧ H.Infinite ∧ IsConnected H ∧ p ∈ S ∧ p ∉ closure H := by
  sorry

end OMA.S_mo_33928
