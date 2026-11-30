import Mathlib

/-!
# When a space embeds into a real topological vector space

Nik Bren, Embedding CW-complexes into infinite-dimensional topological vector
spaces, asks for a topological obstruction to embedding in any vector space.
https://mathoverflow.net/questions/391509

Among Hausdorff spaces, complete regularity is both necessary for embedding in
a real topological vector space and sufficient. Sufficiency uses evaluation into
a product of real lines, which is a complete locally convex space.
-/

open Topology

namespace OMA.S_mo_391509

def evaluate {X : Type*} [TopologicalSpace X] (x : X) (f : C(X, ℝ)) : ℝ := f x

universe u

theorem main : ∀ (X : Type u) [TopologicalSpace X] [T2Space X],
    (∃ (E : Type u) (_ : TopologicalSpace E) (_ : AddCommGroup E)
      (_ : Module ℝ E) (_ : IsTopologicalAddGroup E) (_ : ContinuousSMul ℝ E)
      (e : X → E), IsEmbedding e) ↔
    CompletelyRegularSpace X ∧ IsEmbedding (@evaluate X _) := by
  sorry

end OMA.S_mo_391509
