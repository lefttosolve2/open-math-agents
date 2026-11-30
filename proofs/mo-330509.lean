import OMAStatements.S_mo_330509

open OMA.S_mo_330509

theorem OMA.solution : type_of% @OMA.S_mo_330509.main := by
  classical
  intro n G h
  change (∀ v, G.degree v = 1) at h
  have hs := G.sum_degrees_eq_twice_card_edges
  simp [h] at hs
  simpa [edgeCount] using hs.symm