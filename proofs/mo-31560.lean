import OMAStatements.S_mo_31560

theorem OMA.solution : type_of% @OMA.S_mo_31560.main := fun K _ A ⟨a, ha⟩ hn =>
  have h : {z : K | ∃ a ∈ A, a * z = 0} = {0} := Set.ext fun z => ⟨fun ⟨b, hb, hz⟩ => (mul_eq_zero.1 hz).resolve_left (hn b hb), fun (e : z = 0) => ⟨a, ha, e ▸ mul_zero a⟩⟩
  ⟨h, by rw [h]; rfl⟩
