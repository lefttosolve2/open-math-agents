import OMAStatements.S_mo_441508
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_441508.main := by
  intro K _ _ n A _ _ _ _ π _ hfin hdense I hI
  letI := π.toRingHom.toAlgebra
  obtain ⟨a, haI, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨f, hm, hf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Ideal.comap_ne_bot_of_integral_mem ha haI (hfin a))
  exact (hdense f hf).imp fun x hx h => hx (h _ hm)
