import OMAStatements.S_mo_328425
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_328425.main := by
  intro G H _ _ K _ L _ f h hs
  constructor
  · intro x y e
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective K x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective K y
    change (f a : H ⧸ L) = (f b : H ⧸ L) at e
    apply QuotientGroup.eq.mpr
    rw [h]
    simpa using QuotientGroup.eq.mp e
  · intro y
    obtain ⟨a, ha⟩ := hs y
    exact ⟨QuotientGroup.mk' K a, ha⟩
