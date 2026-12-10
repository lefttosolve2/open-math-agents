import Mathlib

/-!
# Non-isomorphic graphs with the same Laplacian eigenvalues
Source: https://mathoverflow.net/questions/346489

The asker presumes that a graph is not determined by its Laplacian eigenvalues and asks for
examples of pairs (or clusters) of graphs with the same Laplacian eigenvalues.

Claim: for every number of vertices `n ≥ 6` there are two non-isomorphic simple graphs `G`, `H`
on `n` vertices whose Laplacian matrices `D - A` (Mathlib `SimpleGraph.lapMatrix`) have the same
characteristic polynomial, i.e. the same multiset of Laplacian eigenvalues (the Laplacian is real
symmetric, so all its eigenvalues are real and the characteristic polynomial records exactly the
eigenvalues with multiplicity).  Moreover, for `n = 6` the two graphs can be taken connected, so
the phenomenon is not just an artefact of isolated vertices.
-/

namespace OMA.S_mo_346489

open Classical

theorem main :
    (∃ G H : SimpleGraph (Fin 6), G.Connected ∧ H.Connected ∧ ¬ Nonempty (G ≃g H) ∧
      (G.lapMatrix ℝ).charpoly = (H.lapMatrix ℝ).charpoly) ∧
    ∀ n : ℕ, 6 ≤ n → ∃ G H : SimpleGraph (Fin n), ¬ Nonempty (G ≃g H) ∧
      (G.lapMatrix ℝ).charpoly = (H.lapMatrix ℝ).charpoly := by
  sorry

end OMA.S_mo_346489
