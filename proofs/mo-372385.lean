import OMAStatements.S_mo_372385

theorem OMA.solution : type_of% @OMA.S_mo_372385.main := by
  intro R _ I J
  have preimage : (J.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = I ⊔ J := by
    ext x
    rw [Ideal.mem_comap, Ideal.mem_quotient_iff_mem_sup, sup_comm]
  constructor
  · constructor
    · intro hp
      have h := Ideal.isPrime_map_quotientMk_of_isPrime (I := I) (p := I ⊔ J) le_sup_left
      simpa only [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq] using h
    · intro hp
      rw [← preimage]
      exact hp.comap _
  · constructor
    · intro hr y hy
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨n, hn⟩ := hy
      rw [← map_pow, Ideal.mem_quotient_iff_mem_sup, sup_comm J I] at hn
      rw [Ideal.mem_quotient_iff_mem_sup, sup_comm J I]
      exact hr ⟨n, hn⟩
    · intro hr
      rw [← preimage]
      exact hr.comap _
