import Mathlib

namespace OMA.S_mo_378857

/-- Source: https://mathoverflow.net/questions/378857
The complete bipartite graph on 3+3 vertices has six perfect matchings,
indexed by permutations. Its all-one adjacency matrix has permanent zero
over F₃: a finite-field permanent records the matching count modulo the
characteristic, so zero need not mean there are no matchings. The graph
identification of permutations with matchings is not formalized here. -/
theorem main :
    Fintype.card (Equiv.Perm (Fin 3)) = 6 ∧
    Matrix.permanent (fun _ _ : Fin 3 => (1 : ZMod 3)) = 0 := by
  sorry

end OMA.S_mo_378857