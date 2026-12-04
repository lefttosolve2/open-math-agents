import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.Uniformizable

open Filter Set Topology TopologicalSpace

namespace OMA.S_mo_236468

/-!
# Completeness without separation axioms

Source: https://mathoverflow.net/questions/236468/

This answers conditions (a) and (b) of the main question. Require a sequence
of open covers that detects clustering of filters: every proper filter
containing a member of each cover has a cluster point. Also require an
auxiliary uniformity no finer than the given topology, whose Cauchy filters
contain a member of every cover. The auxiliary uniformity need not be
compatible with the given topology. The condition has no separation axiom.

Every compact space satisfies this condition. In a completely regular space
it gives a compatible complete uniformity, and in a Tychonoff space it makes
the image in the Stone–Čech compactification a Gδ, which is Čech completeness.
-/

structure CompleteCovers (X : Type*) [TopologicalSpace X] where
  covers : ℕ → Set (Set X)
  open_member : ∀ n s, s ∈ covers n → IsOpen s
  covers_point : ∀ n x, ∃ s ∈ covers n, x ∈ s
  cluster : ∀ F : Filter X, F.NeBot →
    (∀ n, ∃ s ∈ covers n, s ∈ F) → ∃ x, ClusterPt x F
  witness : UniformSpace X
  coarser : ‹TopologicalSpace X› ≤ witness.toTopologicalSpace
  cauchy_small : ∀ F : Filter X, @Cauchy X witness F → ∀ n, ∃ s ∈ covers n, s ∈ F

def CoverComplete (X : Type*) [TopologicalSpace X] : Prop := Nonempty (CompleteCovers X)

theorem main : ∀ (X : Type*) [t : TopologicalSpace X],
    (CompactSpace X → CoverComplete X) ∧
    (CoverComplete X → CompletelyRegularSpace X →
      ∃ w : UniformSpace X, w.toTopologicalSpace = t ∧ @CompleteSpace X w) ∧
    (CoverComplete X → T35Space X →
      IsGδ (range (stoneCechUnit : X → StoneCech X))) := by
  sorry

end OMA.S_mo_236468
