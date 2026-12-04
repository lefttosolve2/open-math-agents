import OMAStatements.S_mo_428636
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_428636.main := by

  intro D
  refine ⟨fun i => inferInstance, fun z => D.ι_jointly_surjective z,
    fun i j x y => D.ι_eq_iff i j x y, ?_⟩
  intro Y g hg
  have hc : ∀ a : (CategoryTheory.Limits.MultispanShape.prod D.J).L,
      CategoryTheory.CategoryStruct.comp (D.toGlueData.diagram.fst a)
        (g ((CategoryTheory.Limits.MultispanShape.prod D.J).fst a)) =
      CategoryTheory.CategoryStruct.comp (D.toGlueData.diagram.snd a)
        (g ((CategoryTheory.Limits.MultispanShape.prod D.J).snd a)) := by
    rintro ⟨i, j⟩
    exact hg i j
  refine ⟨CategoryTheory.Limits.Multicoequalizer.desc D.toGlueData.diagram Y g hc, ?_, ?_⟩
  · intro i
    exact CategoryTheory.Limits.Multicoequalizer.π_desc D.toGlueData.diagram Y g hc i
  · intro h hh
    apply CategoryTheory.Limits.Multicoequalizer.hom_ext
    intro i
    exact (hh i).trans
      (CategoryTheory.Limits.Multicoequalizer.π_desc D.toGlueData.diagram Y g hc i).symm
