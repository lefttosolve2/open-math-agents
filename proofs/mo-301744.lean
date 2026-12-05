import OMAStatements.S_mo_301744
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_mo_301744.main := by
  intro codes leTest hcont hrefl hanti
  have : DiscreteTopology codes := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    have h₁ : IsOpen ((fun y : codes => leTest (x, y)) ⁻¹' {true}) :=
      (isOpen_discrete _).preimage (hcont.comp (continuous_const.prodMk continuous_id))
    have h₂ : IsOpen ((fun y : codes => leTest (y, x)) ⁻¹' {true}) :=
      (isOpen_discrete _).preimage (hcont.comp (continuous_id.prodMk continuous_const))
    convert h₁.inter h₂ using 1
    ext y
    constructor
    · intro hh
      have hy : y = x := mem_singleton_iff.mp hh
      subst y
      exact ⟨hrefl x, hrefl x⟩
    · rintro ⟨hxy, hyx⟩
      exact hanti y x hyx hxy
  exact TopologicalSpace.separableSpace_iff_countable.mp inferInstance
