import OMAStatements.S_mo_406700

theorem OMA.solution : type_of% @OMA.S_mo_406700.main := fun ι ev f => ⟨fun a ha => by
  by_contra h
  have : (RingHom.ker (ev.comp f)).IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun r =>
    ⟨ι r, RingHom.congr_fun (Subsingleton.elim ((ev.comp f).comp ι) (RingHom.id ℝ)) r⟩
  have : a ∈ RingHom.ker (ev.comp f) := IsLocalRing.eq_maximalIdeal this ▸ (IsLocalRing.mem_maximalIdeal _).2 h
  exact (ha.map ev).ne_zero (RingHom.mem_ker.1 this)⟩
