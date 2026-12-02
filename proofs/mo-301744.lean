import OMAStatements.S_mo_301744
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301744.main := by
  intro codes leTest hcont hrefl hanti
  have hopen : ∀ x : codes, IsOpen ({x} : Set codes) := by
    intro x
    have e : ({x} : Set codes) = (fun y : codes => leTest (x, y)) ⁻¹' {true}
        ∩ (fun y : codes => leTest (y, x)) ⁻¹' {true} := by
      ext y
      constructor
      · intro hy
        have hyx : y = x := hy
        subst hyx
        exact ⟨hrefl y, hrefl y⟩
      · rintro ⟨h1, h2⟩
        exact (hanti x y h1 h2).symm
    rw [e]
    exact ((isOpen_discrete _).preimage (hcont.comp (continuous_const.prodMk continuous_id))).inter
      ((isOpen_discrete _).preimage (hcont.comp (continuous_id.prodMk continuous_const)))
  have hd : DiscreteTopology codes := discreteTopology_iff_isOpen_singleton.2 hopen
  exact TopologicalSpace.separableSpace_iff_countable.1 inferInstance
