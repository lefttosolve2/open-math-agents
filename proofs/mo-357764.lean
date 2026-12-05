import OMAStatements.S_mo_357764
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_357764.main := by
  intro f _ r
  ext x
  constructor
  · intro hx
    rw [Set.mem_setOf_eq, lt_sSup_iff] at hx
    obtain ⟨s, ⟨α, rfl, a, b, ha, hab, hb, hxab, C, hC⟩, hr⟩ := hx
    exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr
      ⟨⟨ha, hab, hb, α, C, hr, hC⟩, hxab⟩⟩⟩
  · intro hx
    obtain ⟨a, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨b, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨⟨ha, hab, hb, α, C, hr, hC⟩, hxab⟩ := Set.mem_iUnion.mp hx
    rw [Set.mem_setOf_eq, lt_sSup_iff]
    exact ⟨(α : ENNReal), ⟨α, rfl, a, b, ha, hab, hb, hxab, C, hC⟩, hr⟩
