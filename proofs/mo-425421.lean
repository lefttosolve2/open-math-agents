import OMAStatements.S_mo_425421
import Mathlib
open CategoryTheory CategoryTheory.Bicategory OMA.S_mo_425421
 theorem OMA.solution : type_of% @OMA.S_mo_425421.main := by
  intro B inst P X Y S f g p q e
  constructor
  · intro E
    constructor
    · intro Z a b i
      let A : triples Z f g := ⟨⟨a,b,i.hom⟩, i.isIso_hom⟩
      let F := comparison Z f g p q e
      haveI : F.IsEquivalence := E Z
      let d := F.objObjPreimageIso A
      let U := (invertible Z f g).ι
      exact ⟨_, (U ⋙ Comma.fst _ _).mapIso d, (U ⋙ Comma.snd _ _).mapIso d, d.hom.hom.w⟩
    · intro Z h k l r H
      let F := comparison Z f g p q e
      haveI : F.IsEquivalence := E Z
      let m : F.obj h ⟶ F.obj k := ObjectProperty.homMk ⟨l,r,H⟩
      refine ⟨F.preimage m, ⟨?_,?_⟩, ?_⟩
      · exact congrArg (fun s : F.obj h ⟶ F.obj k => s.hom.left) (F.map_preimage m)
      · exact congrArg (fun s : F.obj h ⟶ F.obj k => s.hom.right) (F.map_preimage m)
      · intro t ht
        apply F.map_injective
        rw [F.map_preimage]
        exact ObjectProperty.hom_ext _ (Comma.hom_ext _ _ ht.1 ht.2)
  · rintro ⟨A,M⟩ Z
    let F := comparison Z f g p q e
    haveI : F.Full := ⟨by
      intro h k m
      obtain ⟨t, ht, _⟩ := M Z h k m.hom.left m.hom.right m.hom.w
      exact ⟨t, ObjectProperty.hom_ext _ (Comma.hom_ext _ _ ht.1 ht.2)⟩⟩
    haveI : F.Faithful := ⟨by
      intro h k t u H
      obtain ⟨_, _, uniq⟩ := M Z h k _ _ (F.map t).hom.w
      exact (uniq t ⟨rfl,rfl⟩).trans (uniq u ⟨congrArg (fun s : F.obj h ⟶ F.obj k => s.hom.left) H.symm, congrArg (fun s : F.obj h ⟶ F.obj k => s.hom.right) H.symm⟩).symm⟩
    haveI : F.EssSurj := ⟨by
      intro T
      let i := @asIso _ _ _ _ T.obj.hom T.property
      obtain ⟨h,l,r,H⟩ := A Z T.obj.left T.obj.right i
      exact ⟨h, ⟨(invertible Z f g).isoMk (Comma.isoMk l r H)⟩⟩⟩
    change F.IsEquivalence
    exact {}
