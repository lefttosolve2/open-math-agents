import OMAStatements.S_mo_428636

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_428636.main := by
  intro D
  refine ⟨fun _ => inferInstance, D.ι_jointly_surjective, D.ι_eq_iff, ?_⟩
  intro Y g hg
  let I := D.toGlueData.diagram
  have hI (p : D.J × D.J) :
      I.fst p ≫ g p.1 = I.snd p ≫ g p.2 := hg p.1 p.2
  let h := Multicoequalizer.desc I Y g hI
  have hChart (i : D.J) : D.ι i ≫ h = g i :=
    Multicoequalizer.π_desc I Y g hI i
  refine ⟨h, hChart, fun k hk => Multicoequalizer.hom_ext I k h ?_⟩
  exact fun i => (hk i).trans (hChart i).symm
