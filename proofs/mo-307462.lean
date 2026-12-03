import OMAStatements.S_mo_307462

open CategoryTheory CategoryTheory.Limits

namespace OMA.X_mo_307462

private abbrev C := Discrete Bool ⥤ Type

private abbrev evaluationAt (b : Bool) : C ⥤ Type :=
  (evaluation (Discrete Bool) (Type 0)).obj (Discrete.mk b)

private def test (b : Bool) : C :=
  Discrete.functor (fun a : Bool => if a = b then PUnit else Empty)

private theorem end_is_identity (b : Bool) (η : End (evaluationAt b)) : η = 𝟙 (evaluationAt b) := by
  change (η : evaluationAt b ⟶ evaluationAt b) = _
  apply NatTrans.ext
  funext Z
  apply ConcreteCategory.hom_ext
  intro x
  let P := test b
  have he : P.obj (Discrete.mk b) = PUnit := by simp [P,test]
  let p : P.obj (Discrete.mk b) := he.symm ▸ PUnit.unit
  let m : P ⟶ Z := Discrete.natTrans fun a => TypeCat.ofHom (fun z => by
    rcases a with ⟨a⟩
    by_cases h : a = b
    · subst a
      exact x
    · have hempty : P.obj (Discrete.mk a) = Empty := by simp [P,test,h]
      exact (hempty ▸ z : Empty).elim)
  have hm (z : P.obj (Discrete.mk b)) : m.app (Discrete.mk b) z = x := by
    simp [m, Discrete.natTrans]
  have hn := ConcreteCategory.congr_hom (η.naturality m) p
  change η.app Z (m.app (Discrete.mk b) p) = m.app (Discrete.mk b) (η.app P p) at hn
  rwa [hm,hm] at hn

end OMA.X_mo_307462

open OMA.X_mo_307462

theorem OMA.solution : type_of% @OMA.S_mo_307462.main := by
  let F := evaluationAt false
  let G := evaluationAt true
  haveI : Subsingleton (End F) := ⟨fun x y =>
    (end_is_identity false x).trans (end_is_identity false y).symm⟩
  haveI : Subsingleton (End G) := ⟨fun x y =>
    (end_is_identity true x).trans (end_is_identity true y).symm⟩
  haveI : Unique (End F) := uniqueOfSubsingleton (𝟙 F)
  haveI : Unique (End G) := uniqueOfSubsingleton (𝟙 G)
  refine ⟨C,inferInstance,F,G,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,⟨MulEquiv.ofUnique⟩,?_⟩
  constructor
  intro iso
  let Z := test true
  have he : F.obj Z = Empty := by simp [F,evaluationAt,Z,test]
  have hp : G.obj Z = PUnit := by simp [G,evaluationAt,Z,test]
  let z : G.obj Z := hp.symm ▸ PUnit.unit
  exact (he ▸ (iso.app Z).inv z : Empty).elim
