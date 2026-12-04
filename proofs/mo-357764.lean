import OMAStatements.S_mo_357764
import Mathlib

open Set in
open scoped NNReal ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_357764.main := by
  intro f _ r
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_iUnion]
  constructor
  · intro hx
    obtain ⟨s, ⟨α, rfl, hcert⟩, hrs⟩ := lt_sSup_iff.mp hx
    unfold OMA.S_mo_357764.certifies at hcert
    obtain ⟨a, b, ha, hab, hb, hxab, C, hC⟩ := hcert
    exact ⟨a, b, ⟨ha, hab, hb, α, C, hrs, hC⟩, hxab⟩
  · rintro ⟨a, b, ⟨ha, hab, hb, α, C, hr, hC⟩, hx⟩
    have hcert : OMA.S_mo_357764.certifies f x α := by
      unfold OMA.S_mo_357764.certifies
      exact ⟨a, b, ha, hab, hb, hx, C, hC⟩
    exact lt_of_lt_of_le hr (le_sSup ⟨α, rfl, hcert⟩)
