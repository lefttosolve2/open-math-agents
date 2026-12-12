import OMAStatements.S_mo_374707

/-!
Lozio. Realize the individual levels of the simplicial system of tuples.
The face maps act by deleting entries before realization.
-/

open CategoryTheory Simplicial Opposite OMA.S_mo_374707

namespace Lozio

universe u

def changeIndex {n m : ℕ} (a : Fin (m+1) → Fin (n+1)) (X : SSet.{u}) :
    (tuplePower n).obj X ⟶ (tuplePower m).obj X where
  app _ := ↾fun x j => x (a j)
  naturality := by intros; rfl

def tuples : SSet.{u} ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj X :=
    { obj := fun n => (tuplePower n.unop.len).obj X
      map := fun f => changeIndex f.unop X
      map_id := by intros; ext; rfl
      map_comp := by intros; ext; rfl }
  map f :=
    { app := fun n => (tuplePower n.unop.len).map f
      naturality := by intros; ext; rfl }
  map_id := by intros; ext; rfl
  map_comp := by intros; ext; rfl

noncomputable def E : Spaces.{u} ⥤ Spaces.{u} :=
  (Functor.whiskeringRight _ _ _).obj (forget TopCat) ⋙ tuples ⋙
    (Functor.whiskeringRight _ _ _).obj SSet.toTop

def fst (X : SSet.{u}) : (tuplePower 0).obj X ⟶ X where
  app _ := ↾fun x => x 0
  naturality := by intros; rfl

def oneIso : tuplePower.{u} 0 ≅ 𝟭 SSet :=
  NatIso.ofComponents (fun X =>
    { hom := fst X
      inv := { app := fun _ => ↾fun x _ => x
               naturality := by intros; rfl }
      hom_inv_id := by
        ext i x
        funext j
        change x 0 = x j
        rw [Subsingleton.elim (0 : Fin 1) j]
      inv_hom_id := by ext; rfl }) (by intros; ext; rfl)

lemma reflected {K : SSet.{u}} {f g : K ⟶ two.{u}}
    (h : SSet.toTop.map f = SSet.toTop.map g) : f = g := by
  let D := TopCat.discrete.obj (ULift.{u} Bool)
  have : DiscreteTopology D := by dsimp [D]; infer_instance
  let a : TopCat.toSSet.obj D ≅ two := TopCat.toSSetIsoConst D
  let v := (sSetTopAdj.homEquiv two D).symm a.inv
  have hh : SSet.toTop.map f ≫ v = SSet.toTop.map g ≫ v := by rw [h]
  apply (cancel_mono a.inv).mp
  have h1 := congrArg (sSetTopAdj.homEquiv K D) hh
  rwa [Adjunction.homEquiv_naturality_left,Adjunction.homEquiv_naturality_left,
    show sSetTopAdj.homEquiv two D v = a.inv from Equiv.apply_symm_apply _ _] at h1

end Lozio

theorem OMA.solution : type_of% @OMA.S_mo_374707.main := by
  refine ⟨Lozio.E,?_,?_,?_⟩
  · exact ⟨CategoryTheory.Functor.isoWhiskerRight Lozio.oneIso SSet.toTop ≪≫
      CategoryTheory.Functor.leftUnitor _⟩
  · intro n
    exact ⟨Iso.refl _⟩
  · intro h
    let a : (tuplePower 1).obj two ⟶ (tuplePower 0).obj two :=
      Lozio.changeIndex (SimplexCategory.δ (0 : Fin 2)) two
    let b : (tuplePower 1).obj two ⟶ (tuplePower 0).obj two :=
      Lozio.changeIndex (SimplexCategory.δ (1 : Fin 2)) two
    have hh : SSet.toTop.map a = SSet.toTop.map b := h
    have hfg : a ≫ Lozio.fst _ = b ≫ Lozio.fst _ := by
      apply Lozio.reflected
      rw [Functor.map_comp,Functor.map_comp,hh]
    have hxy := NatTrans.congr_app hfg (op ⦋0⦌)
    let pair : Fin 2 → ULift Bool := fun i => ULift.up (decide (i = 0))
    have bad : (a ≫ Lozio.fst _).app (op ⦋0⦌) pair =
        (b ≫ Lozio.fst _).app (op ⦋0⦌) pair := by rw [hxy]
    change ULift.up false = ULift.up true at bad
    exact Bool.false_ne_true (congrArg ULift.down bad)
