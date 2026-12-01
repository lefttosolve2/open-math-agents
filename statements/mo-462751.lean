import Mathlib

/-!
# Neighborhood-bounded regular graphs: the case (24, 12, 7)

Source: https://mathoverflow.net/questions/462751

The question asks whether there exists a simple 12-regular graph on 24 vertices in
which each adjacent pair has at least 7 common neighbors.
-/

namespace OMA.S_mo_462751

noncomputable def Nbr (G : SimpleGraph (Fin 24)) (u : Fin 24) : Finset (Fin 24) := by
  classical
  exact Finset.univ.filter (G.Adj u)

theorem main : ∃ G : SimpleGraph (Fin 24), (∀ u, (Nbr G u).card = 12) ∧
    ∀ u v, G.Adj u v → 7 ≤ (Nbr G u ∩ Nbr G v).card := by
  sorry

end OMA.S_mo_462751
