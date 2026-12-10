import OMAStatements.S_mo_442876

namespace OMA.P_mo_442876

open OMA.S_mo_442876

private theorem pshHom_ext {S : SiteWithPt} {F G : PSh S} {η₁ η₂ : PShHom F G}
    (h : ∀ U x, η₁.app U x = η₂.app U x) : η₁ = η₂ := by
  cases η₁
  cases η₂
  congr
  funext U x
  exact h U x

private def yonedaEquiv (S : SiteWithPt) (U : S.Obj) (F : PSh S) :
    Equiv (PShHom (yoneda S U) F) (F.val U) where
  toFun η := η.app U (S.id U)
  invFun x := {
    app := fun _ f => F.res f x
    naturality := fun f g => F.res_comp f g x
  }
  left_inv η := by
    apply pshHom_ext
    intro V f
    dsimp only
    rw [← η.naturality f (S.id U)]
    change η.app V (S.comp f (S.id U)) = η.app V f
    rw [S.comp_id f]
  right_inv x := F.res_id x

private theorem part1 (S : SiteWithPt) (U : S.Obj) (F : PSh S) :
    Nonempty (Equiv (PShHom (yoneda S U) F) (F.val U)) :=
  ⟨yonedaEquiv S U F⟩

private theorem part2 (S : SiteWithPt) (D : EnrichedTensorCat S) (U : S.Obj) (X Y : D.Obj) :
    Nonempty (Equiv (D.Hom (D.tensor (yoneda S U) X) Y) ((D.eHom X Y).val U)) ∧
    Nonempty (Equiv (D.Hom X (D.cotensor (yoneda S U) Y)) ((D.eHom X Y).val U)) ∧
    Nonempty (Equiv (((externalize D).fiber S.pt).Hom X Y) (D.Hom X Y)) :=
  ⟨⟨(D.tensorAdj (yoneda S U) X Y).trans (yonedaEquiv S U (D.eHom X Y))⟩,
   ⟨(D.cotensorAdj (yoneda S U) X Y).trans (yonedaEquiv S U (D.eHom X Y))⟩,
   ⟨D.globalEquiv X Y⟩⟩

private theorem part3 (S : SiteWithPt) (D : EnrichedCat S) (U : S.Obj) :
    IsSurj (condObjRes (externalizeEnriched D) U) :=
  fun X => ⟨X, rfl⟩

private theorem part4 :
    TwoPtObj.pt ≠ TwoPtObj.pair ∧
    (∃ X Y : ((externalizeEnriched BoolEnrichedCat).fiber .pt).Obj, X ≠ Y) ∧
    (∃ f g : ((externalizeEnriched BoolEnrichedCat).fiber .pt).Hom true true, f ≠ g) ∧
    ¬ IsSurj (condObjRes NonConstCondCat .pair) := by
  refine ⟨(fun h => by cases h),
          ⟨false, true, fun h => Bool.false_ne_true h⟩,
          ⟨false, true, fun h => Bool.false_ne_true h⟩,
          ?_⟩
  intro hsurj
  rcases hsurj true with ⟨u, hu⟩
  cases hu

end OMA.P_mo_442876

theorem OMA.solution : type_of% @OMA.S_mo_442876.main :=
  ⟨OMA.P_mo_442876.part1,
   OMA.P_mo_442876.part2,
   OMA.P_mo_442876.part3,
   OMA.P_mo_442876.part4⟩
