import OMAStatements.S_mo_330509

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_330509.main := by
  classical
  intro n G h
  have hdeg : ∀ v : Fin n, G.degree v = 1 := by
    intro v
    simpa [OMA.S_mo_330509.vertexDegree] using h v
  have hsum : (∑ v : Fin n, G.degree v) = n := by
    simp [hdeg]
  have hhand : (∑ v : Fin n, G.degree v) = 2 * OMA.S_mo_330509.edgeCount G := by
    simpa [OMA.S_mo_330509.edgeCount] using
      (SimpleGraph.sum_degrees_eq_twice_card_edges G)
  omega
