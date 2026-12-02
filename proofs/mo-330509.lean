import OMAStatements.S_mo_330509

theorem OMA.solution : type_of% @OMA.S_mo_330509.main := by
  classical
  intro n G h
  unfold OMA.S_mo_330509.vertexDegree at h
  unfold OMA.S_mo_330509.edgeCount
  calc
    2 * G.edgeFinset.card = ∑ v, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
    _ = n := by simp [h]
