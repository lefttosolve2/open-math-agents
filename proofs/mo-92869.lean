import OMAStatements.S_mo_92869

-- Problem: mo-92869
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_92869.main := by
  rintro V _ _ G _ htrans ⟨φ⟩
  have hdeg : ∀ v w : V, G.degree v = G.degree w := by
    intro v w
    obtain ⟨e, he⟩ := htrans v w
    rw [← he]
    exact (e.degree_eq v).symm
  have h2 : ∀ v : V, 2 * G.degree v + 1 = Fintype.card V := by
    intro v
    have h1 : Gᶜ.degree (φ v) = G.degree v := φ.degree_eq v
    rw [SimpleGraph.degree_compl, hdeg (φ v) v] at h1
    have h3 := G.degree_lt_card_verts v
    omega
  refine ⟨?_, h2⟩
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · left
    exact Fintype.card_eq_zero
  · right
    have hs := G.sum_degrees_eq_twice_card_edges
    rw [Finset.sum_congr rfl (fun w _ => hdeg w v), Finset.sum_const, Finset.card_univ, smul_eq_mul] at hs
    have h2v := h2 v
    have he : Even (Fintype.card V * G.degree v) := ⟨G.edgeFinset.card, by rw [hs, two_mul]⟩
    rcases Nat.even_mul.1 he with h | h
    · obtain ⟨r, hr⟩ := h
      omega
    · obtain ⟨j, hj⟩ := h
      omega
