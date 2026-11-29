import Mathlib

namespace OMA.S_arxiv_2407_12218

open BinaryTree Finset PowerSeries
open scoped PowerSeries

/-- The depth of the rightmost leaf of an ordered full binary tree. -/
def rightDepth : BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ _ r => rightDepth r + 1

/-- The number of jumps in the depth-first traversal. -/
def jumps : BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ l r => jumps l + jumps r + if l = .nil then 0 else 1

def weight {R : Type} [CommRing R] (t q : R) (T : BinaryTree Unit) : R :=
  t ^ rightDepth T * q ^ jumps T

/-- The coefficient of Xⁿ enumerates the trees with n internal nodes. -/
def enumerator {R : Type} [CommRing R] (t q : R) : R⟦X⟧ :=
  PowerSeries.mk fun n => ∑ T ∈ treesOfNumNodesEq n, weight t q T

/--
Shalosh B. Ekhad and Doron Zeilberger, *Exploring Werner Krandick's Binary Tree
Jump Statistics*, arXiv:2407.12218v2, Theorem 1
(https://arxiv.org/abs/2407.12218).

The generating series marking internal vertices, rightmost-leaf depth, and
jumps satisfies the functional equation obtained by splitting the left subtree
into the leaf and nonleaf cases. The two marking parameters can be taken
as indeterminates by choosing an appropriate polynomial coefficient ring.
-/
theorem main : ∀ (R : Type) [CommRing R] (t q : R),
    enumerator t q = 1 + X *
      (C t * enumerator 0 q + C (t * q) * (enumerator 1 q - enumerator 0 q)) *
      enumerator t q := by sorry

end OMA.S_arxiv_2407_12218
