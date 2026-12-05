import OMAStatements.S_mo_271382

theorem OMA.solution : type_of% @OMA.S_mo_271382.main := by
  intro m n h x
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (I := OMA.S_mo_271382.reln (m + 2)) x.val
  have hx : z ∈ OMA.S_mo_271382.reln m := by
    have hx0 := x.property
    rw [RingHom.mem_ker, ← hz, Ideal.Quotient.factor_mk] at hx0
    exact Ideal.Quotient.eq_zero_iff_mem.mp hx0
  refine ⟨⟨Ideal.Quotient.mk (OMA.S_mo_271382.reln n) z, ?_⟩, ?_⟩
  · rw [RingHom.mem_ker, Ideal.Quotient.factor_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  · apply Subtype.ext
    change OMA.S_mo_271382.trunc h (Ideal.Quotient.mk (OMA.S_mo_271382.reln n) z) = x.val
    rw [Ideal.Quotient.factor_mk, ← hz]
