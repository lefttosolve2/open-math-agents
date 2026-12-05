import OMAStatements.S_mo_328425
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_328425.main := by
  intro G H _ _ K _ L _ f h hs
  constructor
  · intro x y hxy
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    rw [QuotientGroup.map_mk, QuotientGroup.map_mk, QuotientGroup.eq] at hxy
    apply QuotientGroup.eq.mpr
    rw [h, Subgroup.mem_comap, map_mul, map_inv]
    exact hxy
  · intro y
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨x, hx⟩ := hs (b : H ⧸ L)
    exact ⟨x, by rw [QuotientGroup.map_mk]; exact hx⟩
