import Mathlib

/-!
# Independence of the order of iterated commutators

Marcel Braukhoff, *Global analytic solutions of the semiconductor Boltzmann-Dirac-Benney
equation with relaxation time approximation*, Section 1.1, the remark on well-definedness
of the operators L indexed by multi-indices following the abstract existence theorem.
https://arxiv.org/abs/1803.00379

The operators A commute pairwise. The nested right commutator with these operators
depends only on their multiplicities, so it is independent of the list chosen to
represent a multi-index. The ring can in particular be the endomorphism ring of
the common invariant subspace.
-/

namespace OMA.S_arxiv_1803_00379

def rightCommutator {R : Type*} [Ring R] (L A : R) : R := L * A - A * L

theorem main :
    ∀ {R ι : Type*} [Ring R] (L : R) (A : ι → R),
    (∀ i j, Commute (A i) (A j)) → ∀ (s t : List ι), s.Perm t →
    s.foldl (fun B i => rightCommutator B (A i)) L =
      t.foldl (fun B i => rightCommutator B (A i)) L := by
  sorry

end OMA.S_arxiv_1803_00379
