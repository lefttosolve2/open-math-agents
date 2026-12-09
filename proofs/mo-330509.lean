-- Credit: @longvvy
import OMAStatements.S_mo_330509

theorem OMA.solution : type_of% @OMA.S_mo_330509.main := by
  intro n G h
  classical
  have h1 : ∀ v, G.degree v = 1 := fun v => by
    have := h v
    unfold OMA.S_mo_330509.vertexDegree at this
    convert this
  have h3 := G.sum_degrees_eq_twice_card_edges
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one] at h3
  unfold OMA.S_mo_330509.edgeCount
  convert h3.symm
