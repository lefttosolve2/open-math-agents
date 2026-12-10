import OMAStatements.S_mo_330509

open OMA.S_mo_330509

theorem OMA.solution : type_of% @OMA.S_mo_330509.main := by
  intro n G h
  classical
  have h1 := SimpleGraph.sum_degrees_eq_twice_card_edges G
  have h2 : ∑ v : Fin n, G.degree v = n := by
    simp [show ∀ v, G.degree v = 1 by simpa [vertexDegree] using h]
  have h3 : edgeCount G = G.edgeFinset.card := by unfold edgeCount; congr 1
  omega
