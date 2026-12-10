import OMAStatements.S_mo_74651

theorem OMA.solution : type_of% @OMA.S_mo_74651.main := by
  intro P _ deg h g A N K adj rr
  have h0 := rr 0
  have hK := rr K
  simp only [sub_zero, sub_self, map_zero] at h0 hK
  have hdeg : deg K = deg A + deg N := by rw [adj, map_add]
  refine ⟨by linarith, ?_⟩
  constructor
  · intro e
    have : (g : ℤ) = 1 := by linarith
    exact_mod_cast this
  · intro e
    subst e
    push_cast at h0 hK ⊢
    linarith
