import OMAStatements.S_mo_263535

open OMA.S_mo_263535

theorem OMA.solution : type_of% @OMA.S_mo_263535.main := by
  intro n G _ h
  have hsum : ∑ v : Fin n, G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Fin n, G.degree v = n * 3 := by
    simp [h]
  have hn : n * 3 = 2 * G.edgeFinset.card := hdeg.symm.trans hsum
  refine ⟨G.edgeFinset.card - n, ?_⟩
  omega
