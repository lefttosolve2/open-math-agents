import OMAStatements.S_mo_404902

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace OMA.S_mo_404902

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

omit [IsGrothendieckAbelian.{w} C] in
private theorem image_eq_top_iff {X Y : C} (f : X ⟶ Y) (P : Subobject X) :
    (Subobject.«exists» f).obj P = ⊤ ↔ Epi (P.arrow ≫ f) := by
  let I := Subobject.imageFactorisation f P
  let J := Image.imageFactorisation (P.arrow ≫ f)
  let e := I.isImage.isoExt J.isImage
  have h : Subobject.mk (I.F.m) = Subobject.mk (J.F.m) :=
    Subobject.mk_eq_mk_of_comm _ _ e (I.isImage.isoExt_hom_m J.isImage)
  have h' : (Subobject.«exists» f).obj P = Subobject.mk (image.ι (P.arrow ≫ f)) := by
    change Subobject.mk ((Subobject.«exists» f).obj P).arrow =
      Subobject.mk (image.ι (P.arrow ≫ f)) at h
    exact (Subobject.mk_arrow _).symm.trans h
  rw [h', ← Subobject.epi_iff_mk_eq_top]
  exact ⟨fun h => by let := h; exact epi_of_epi_image _, fun h => by
    let := h
    exact epi_image_of_epi _⟩

theorem noetherian_source_subobject (hC : HasNoetherianUnions C)
    {X Y : C} [IsNoetherianObject Y] (f : X ⟶ Y) [Epi f] :
    ∃ P : Subobject X, IsNoetherianObject (P : C) ∧ Epi (P.arrow ≫ f) := by
  obtain ⟨A, hA, hd, hnoeth, hs⟩ := hC X
  let im := (Subobject.«exists» f).obj
  have gc : GaloisConnection im (Subobject.pullback f).obj := (Subobject.existsPullbackAdj f).gc
  have him : im ⊤ = ⊤ := (image_eq_top_iff f ⊤).mpr inferInstance
  have hsup : sSup (im '' A) = ⊤ := by rw [sSup_image, ← gc.l_sSup, hs, him]
  obtain ⟨P, hP⟩ := WellFoundedGT.exists_maximal (inferInstance : WellFoundedGT (Subobject Y))
    (im '' A) (hA.image _)
  obtain ⟨U, hU, rfl⟩ := hP.1
  refine ⟨U, hnoeth U hU, (image_eq_top_iff f U).mp ?_⟩
  apply top_unique
  rw [← hsup]
  apply sSup_le
  rintro _ ⟨V, hV, rfl⟩
  obtain ⟨W, hW, hUW, hVW⟩ := hd U hU V hV
  exact (gc.monotone_l hVW).trans (hP.2 ⟨W, hW, rfl⟩ (gc.monotone_l hUW))

end OMA.S_mo_404902

open OMA.S_mo_404902

theorem OMA.solution : type_of% @OMA.S_mo_404902.main := @noetherian_source_subobject
