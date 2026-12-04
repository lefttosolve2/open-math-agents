import OMAStatements.S_mo_328425
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_328425.main := by
  intro G H _ _ K _ L _ f h hsurj
  constructor
  · rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [QuotientGroup.map_mk, QuotientGroup.eq_one_iff] at hx
    rw [QuotientGroup.eq_one_iff, h]
    exact Subgroup.mem_comap.mpr hx
  · intro y
    obtain ⟨g, hg⟩ := hsurj y
    exact ⟨(g : G ⧸ K), by rw [QuotientGroup.map_mk]; simpa using hg⟩
