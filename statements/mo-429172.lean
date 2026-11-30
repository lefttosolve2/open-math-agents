import Mathlib

/-!
# Zero-dimensional Fulton–MacPherson strata on the line

Banana23, On the zero-dimensional strata of the Fulton–MacPherson compactification.
https://mathoverflow.net/questions/429172/on-the-zero-dimensional-strata-of-the-fulton-macpherson-conpactification

For the compactification reduced by translations and positive dilations, use
the ordered tree stratum model of Dev Sinha, Manifold-theoretic compactifications
of configuration spaces, Proposition 3.10 and Section 4.4.
https://arxiv.org/abs/math/0306385

At a vertex with k + 2 ordered children, put the leftmost and rightmost positions
at 0 and 1. The k + 1 consecutive gaps form an open k-simplex. Thus a fixed planar
tree with labeled leaves has a single connected product of open simplices as
its stratum. The theorem identifies precisely which of these strata are points.
-/

namespace OMA.S_mo_429172

open scoped BigOperators

inductive PlanarTree where
  | leaf
  | branch (k : ℕ) (children : Fin (k + 2) → PlanarTree)

def PlanarTree.Leaves : PlanarTree → Type
  | .leaf => Unit
  | .branch _ children => Σ i, (children i).Leaves

structure LabelledTree (n : ℕ) where
  shape : PlanarTree
  labels : shape.Leaves ≃ Fin n

abbrev Gaps (k : ℕ) := {g : Fin (k + 1) → ℝ // (∀ i, 0 < g i) ∧ ∑ i, g i = 1}

def PlanarTree.Stratum : PlanarTree → Type
  | .leaf => Unit
  | .branch k children => Gaps k × ((i : Fin (k + 2)) → (children i).Stratum)

def PlanarTree.IsBinary : PlanarTree → Prop
  | .leaf => True
  | .branch k children => k = 0 ∧ ∀ i, (children i).IsBinary

theorem main : ∀ n (t : LabelledTree n), Subsingleton t.shape.Stratum ↔ t.shape.IsBinary := by
  sorry

end OMA.S_mo_429172
