import OMAStatements.S_mo_409999
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_409999.main := by
  intro k _ C _ _ _ G hG hsep hend χ hχ
  refine ⟨G, hG, fun z => ?_⟩
  obtain ⟨a, ha⟩ := hend (z.app G)
  have hz : z = OMA.S_mo_409999.scalar a := by
    ext X
    apply hsep
    intro h
    have := z.naturality h
    simp only [Functor.id_map, Functor.id_obj] at this
    rw [this, ha]
    simp [OMA.S_mo_409999.scalar]
  rw [hz, hχ, ← ha, hz]
