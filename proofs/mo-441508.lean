-- Credit: @zhibuzhibu
import OMAStatements.S_mo_441508

theorem OMA.solution : type_of% @OMA.S_mo_441508.main := by
  intro K _ _ n A _ _ _ _ π _ h g I j
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot j
  obtain ⟨p, hp, hpa⟩ := h a
  obtain ⟨i, hi0, hiI⟩ := Ideal.exists_coeff_ne_zero_mem_comap_of_root_mem ha0 haI hp.ne_zero hpa
  obtain ⟨x, hx⟩ := g (p.coeff i) hi0
  refine ⟨x, ?_⟩
  intro hVanish
  exact hx (hVanish (π (p.coeff i)) hiI)
