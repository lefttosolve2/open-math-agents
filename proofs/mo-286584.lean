import OMAStatements.S_mo_286584

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_286584.main := by
  classical
  intro J _ hJ D _ _ _
  constructor
  · constructor
    intro F
    let I (j : J) : InjectivePresentation (F.obj j) :=
      (EnoughInjectives.presentation (F.obj j)).some
    let H (j : J) := (evaluationRightAdjoint D j).obj (I j).J
    let g (j : J) : F ⟶ H j := (evaluationAdjunctionLeft D j).homEquiv F (I j).J (I j).f
    let f := Pi.lift g
    have : ∀ j : J, Injective (H j) :=
      fun j => (evaluationAdjunctionLeft D j).map_injective _ (I j).injective
    have hf (j : J) : Mono (f.app j) := by
      let adj := evaluationAdjunctionLeft D j
      have he : f.app j ≫ ((Pi.π H j).app j ≫ adj.counit.app (I j).J) = (I j).f := by
        rw [← Category.assoc, ← NatTrans.comp_app, show f ≫ Pi.π H j = g j from Pi.lift_π g j]
        have h := (adj.homEquiv F (I j).J).symm_apply_apply (I j).f
        rw [Adjunction.homEquiv_counit] at h
        exact h
      exact mono_of_mono_fac he
    exact ⟨⟨∏ᶜ H, inferInstance, f, NatTrans.mono_of_mono_app f⟩⟩
  · constructor
    · intro h
      constructor
      intro X
      let P : ProjectivePresentation ((Functor.const J).obj X) :=
        (EnoughProjectives.presentation _).some
      let L : (J ⥤ D) ⥤ D := colim
      let adj : L ⊣ Functor.const J := colimConstAdj
      have : (Functor.const J : D ⥤ J ⥤ D).PreservesEpimorphisms :=
        ⟨fun f _ => NatTrans.epi_of_epi_app _⟩
      have : Projective (L.obj P.p) := adj.map_projective _ P.projective
      have : Epi (adj.counit.app X) := by
        let j : J := hJ.some
        have he : colimit.ι ((Functor.const J).obj X) j ≫ adj.counit.app X = 𝟙 X := by
          change colimit.ι _ j ≫ colimit.desc _ _ = _
          simp
        have : Epi (𝟙 X) := ⟨fun g h hgh => by simpa only [Category.id_comp] using hgh⟩
        exact epi_of_epi_fac he
      exact ⟨{ p := L.obj P.p, f := L.map P.f ≫ adj.counit.app X }⟩
    · intro h
      constructor
      intro F
      let P (j : J) : ProjectivePresentation (F.obj j) :=
        (EnoughProjectives.presentation (F.obj j)).some
      let H (j : J) := (evaluationLeftAdjoint D j).obj (P j).p
      let g (j : J) : H j ⟶ F :=
        ((evaluationAdjunctionRight D j).homEquiv (P j).p F).symm (P j).f
      let f := Sigma.desc g
      have : ∀ j : J, Projective (H j) :=
        fun j => (evaluationAdjunctionRight D j).map_projective _ (P j).projective
      have hf (j : J) : Epi (f.app j) := by
        let adj := evaluationAdjunctionRight D j
        have he : (adj.unit.app (P j).p ≫ (Sigma.ι H j).app j) ≫ f.app j = (P j).f := by
          rw [Category.assoc, ← NatTrans.comp_app, show Sigma.ι H j ≫ f = g j from Sigma.ι_desc g j]
          have h := (adj.homEquiv (P j).p F).apply_symm_apply (P j).f
          rw [Adjunction.homEquiv_unit] at h
          exact h
        exact epi_of_epi_fac he
      have : ∀ j, Epi (f.app j) := hf
      have hf' : Epi f := NatTrans.epi_of_epi_app f
      have hproj : Projective (∐ H) := by
        constructor
        intro Y Z a e he
        let l (j : J) : H j ⟶ Y := Projective.factorThru (Sigma.ι H j ≫ a) e
        refine ⟨Sigma.desc l, ?_⟩
        apply Sigma.hom_ext
        intro j
        simp [l]
      exact ⟨{ p := ∐ H, projective := hproj, f := f, epi := hf' }⟩
