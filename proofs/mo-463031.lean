import OMAStatements.S_mo_463031

open CategoryTheory CategoryTheory.Limits
universe u v u' v'
namespace D8SerreKernel

lemma whole : ∀ (C : Type u) [Category.{v} C] [Abelian C]
    (D : Type u') [Category.{v'} D] [Preadditive D]
    (P : ObjectProperty C) [P.IsSerreClass] (Q : C ⥤ D)
    [Q.IsLocalization P.isoModSerre] [Q.Additive]
    (X Y : C) (phi : Q.obj X ⟶ Q.obj Y),
  ∃ (X' : C) (s : X' ⟶ X) (f : X' ⟶ Y),P.isoModSerre s ∧ Q.map s ≫ phi=Q.map f ∧
    (∃ h : (Q.map (kernel.ι f) ≫ Q.map s) ≫ phi=0,
      Nonempty (IsLimit (KernelFork.ofι (Q.map (kernel.ι f) ≫ Q.map s) h))) ∧
    (∃ h : phi ≫ Q.map (cokernel.π f)=0,
      Nonempty (IsColimit (CokernelCofork.ofπ (Q.map (cokernel.π f)) h))) := by
  intro C _ _ D _ _ P _ Q _ _ X Y phi
  obtain ⟨a,ha⟩ := Localization.exists_rightFraction Q P.isoModSerre phi
  have hfac : Q.map a.s ≫ phi=Q.map a.f := by
    rw [ha]
    exact a.map_s_comp_map Q (Localization.inverts Q P.isoModSerre)
  letI : IsIso (Q.map a.s) := Localization.inverts Q P.isoModSerre a.s a.hs
  letI : PreservesLimit (parallelPair a.f 0) Q :=
    ObjectProperty.SerreClassLocalization.preservesKernel Q P a.f
  letI : PreservesColimit (parallelPair a.f 0) Q :=
    ObjectProperty.SerreClassLocalization.preservesCokernel Q P a.f
  have hk : IsLimit ((KernelFork.ofι (kernel.ι a.f) (kernel.condition a.f)).map Q) :=
    KernelFork.mapIsLimit _ (kernelIsKernel a.f) Q
  have hc : IsColimit ((CokernelCofork.ofπ (cokernel.π a.f) (cokernel.condition a.f)).map Q) :=
    CokernelCofork.mapIsColimit _ (cokernelIsCokernel a.f) Q
  refine ⟨a.X',a.s,a.f,a.hs,hfac,?_,?_⟩
  · have hz : (Q.map (kernel.ι a.f) ≫ Q.map a.s) ≫ phi=0 := by
      rw [Category.assoc,hfac,← Q.map_comp,kernel.condition,Q.map_zero]
    refine ⟨hz,⟨?_⟩⟩
    exact IsKernel.ofIso (Q.map a.f) hk (KernelFork.ofι _ hz) (asIso (Q.map a.s))
      (Iso.refl _) (Iso.refl _) (by simpa using hfac) (by
        change (𝟙 (Q.obj (kernel a.f))) ≫ (Q.map (kernel.ι a.f) ≫ Q.map a.s)=_
        exact Category.id_comp _)
  · have hz : phi ≫ Q.map (cokernel.π a.f)=0 := by
      apply (cancel_epi (Q.map a.s)).mp
      rw [← Category.assoc,hfac,← Q.map_comp,cokernel.condition,Q.map_zero,comp_zero]
    refine ⟨hz,⟨?_⟩⟩
    exact IsCokernel.ofIsoComp (Q.map a.f) phi (asIso (Q.map a.s)) hfac hc

end D8SerreKernel

theorem OMA.solution : type_of% @OMA.S_mo_463031.main := D8SerreKernel.whole
