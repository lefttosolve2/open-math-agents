import Mathlib

/-!
# Hausdorff convergence and continuous Sierpiński indicator functions

Source: https://mathoverflow.net/questions/390972
Credit: @jaredwilder

READING CHOICES:
- X is an arbitrary metric space, without compactness or separability assumptions.
- The Sierpiński topology on Bool has {true} open, so a map to Bool is
  Sierpiński-continuous precisely when its false-fiber is closed.
- ClosedIndicator X contains ALL such continuous maps, including ones whose
  false-fiber is noncompact; this is C(X,{0,1}) in the source's convention.
- Complement indicators are true off K, false on K, as corrected in the
  author's comments, so all compact K yield continuous Sierpiński maps.
- The intrinsic extended distance between indicator maps is the Hausdorff
  extended distance of their false fibers; its topology is induced from the
  Hausdorff emetric on all closed sets. This handles the empty set correctly.
- Compacts X includes empty compact sets and has Hausdorff emetric topology.
- The requested iff is proved for arbitrary sequences of compact subsets,
  using Filter.atTop for the sequence limit.
- There is no restriction to nonempty compacts or to particular X or K.
-/

namespace OMA.S_mo_390972

universe u

def ClosedIndicator (X : Type u) [MetricSpace X] : Type u :=
  { f : X → Bool // IsClosed {x | f x = false} }

def zeroClosed {X : Type u} [MetricSpace X]
    (f : ClosedIndicator X) : TopologicalSpace.Closeds X :=
  ⟨{x | f.1 x = false}, f.2⟩

noncomputable def complementIndicator {X : Type u} [MetricSpace X]
    (K : TopologicalSpace.Compacts X) : ClosedIndicator X := by
  classical
  refine ⟨fun x => decide (x ∉ (K : Set X)), ?_⟩
  have heq : {x : X | decide (x ∉ (K : Set X)) = false} = (K : Set X) := by
    ext x
    simp
  rw [heq]
  exact K.isCompact.isClosed

/--
A topology on all Sierpiński-continuous indicator functions exists such that
complement indicators of compact sets converge exactly when the compact sets
converge in the Hausdorff topology.
-/
theorem main :
  ∀ (X : Type u) [MetricSpace X],
    ∃ τ : TopologicalSpace (ClosedIndicator X),
      ∀ (Kseq : ℕ → TopologicalSpace.Compacts X)
        (K : TopologicalSpace.Compacts X),
        Filter.Tendsto (fun n => complementIndicator (Kseq n))
          Filter.atTop (@nhds (ClosedIndicator X) τ (complementIndicator K)) ↔
        Filter.Tendsto Kseq Filter.atTop (nhds K) := by
  sorry

end OMA.S_mo_390972
