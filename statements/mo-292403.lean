import Mathlib

/-!
# Being a connected component is local (qcqs schemes)
Source: https://mathoverflow.net/questions/292403
The asker has a quasi-compact quasi-separated scheme X, a closed subscheme Z and an affine open
U containing Z such that Z is a connected component of U, and asks whether Z is then a
connected component of X. Only the underlying topological space matters. The claim below says
yes: if a closed subset Z of a qcqs scheme X is a connected component of an affine open
subscheme U, then Z is a connected component of X.
-/

namespace OMA.S_mo_292403

open AlgebraicGeometry

theorem main : ∀ (X : Scheme) [CompactSpace X] [QuasiSeparatedSpace X]
    (U : X.Opens), IsAffineOpen U → ∀ (Z : Set X), IsClosed Z →
    (∃ z ∈ (U : Set X), Z = connectedComponentIn (U : Set X) z) →
    ∃ x : X, Z = connectedComponent x := by
  sorry

end OMA.S_mo_292403
