import OMAStatements.S_mo_428636
import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_428636.main := by
  intro D
  refine ⟨fun _ => inferInstance,D.ι_jointly_surjective,D.ι_eq_iff,?_⟩
  intro Y g hg
  let h (p : D.J × D.J) : D.toGlueData.diagram.fst p ≫ g p.1 =
      D.toGlueData.diagram.snd p ≫ g p.2 := hg p.1 p.2
  let f := Multicoequalizer.desc D.toGlueData.diagram Y g h
  have hf (i : D.J) : D.ι i ≫ f = g i :=
    Multicoequalizer.π_desc D.toGlueData.diagram Y g h i
  refine ⟨f,hf,?_⟩
  intro k hk
  apply Multicoequalizer.hom_ext
  intro i
  exact (hk i).trans (hf i).symm
