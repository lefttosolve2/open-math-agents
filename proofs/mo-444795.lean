import OMAStatements.S_mo_444795

open CategoryTheory

namespace OMA.S_mo_444795

theorem type_total : IsTotal (Type) := by
  let F : (Typeᵒᵖ ⥤ Type) ⥤ Type :=
    { obj := fun φ => φ.obj (Opposite.op PUnit)
      map := fun α => α.app _ }
  have adj : F ⊣ (yoneda : Type ⥤ Typeᵒᵖ ⥤ Type) := Adjunction.mkOfHomEquiv
    { homEquiv := fun φ X =>
        { toFun := fun f =>
            { app := fun Y => TypeCat.ofHom (fun y => TypeCat.ofHom (fun t =>
                f (φ.map (TypeCat.ofHom (fun _ => t) : PUnit ⟶ Y.unop).op y)))
              naturality := by
                intro Y Z g
                ext y
                show @Eq (Z.unop ⟶ X) _ _
                ext t
                simp
                have e : g ≫ (TypeCat.ofHom (fun _ : PUnit.{1} => t)).op =
                    (TypeCat.ofHom (fun _ : PUnit.{1} => g.unop t)).op := by
                  apply Quiver.Hom.unop_inj; ext; rfl
                rw [← e, FunctorToTypes.map_comp_apply] }
          invFun := fun α => TypeCat.ofHom (fun z => (show PUnit ⟶ X from α.app (Opposite.op PUnit) z) PUnit.unit)
          left_inv := by
            intro f
            have h1 : (TypeCat.ofHom (fun _ : PUnit.{1} => PUnit.unit) : PUnit.{1} ⟶ PUnit.{1}) = 𝟙 _ := by
              ext ⟨⟩
            ext z
            simp [h1]
            done
          right_inv := by
            intro α
            ext Y y
            show @Eq (Y.unop ⟶ X) _ _
            ext t
            have h2 := NatTrans.naturality_apply α (TypeCat.ofHom (fun _ => t) : PUnit.{1} ⟶ Y.unop).op y
            have := congrArg (fun h : PUnit.{1} ⟶ X => h PUnit.unit) h2
            simp at this ⊢
            done }
      homEquiv_naturality_left_symm := by
        intros; rfl
      homEquiv_naturality_right := by
        intros; rfl }
  exact ⟨_, ⟨adj⟩⟩


def OrdC : Type 1 := Ordinal.{0}

def OrdC.val (a : OrdC) : Ordinal.{0} := a
def OrdC.mk (a : Ordinal.{0}) : OrdC := a

instance : Category.{0} OrdC where
  Hom a b := PLift (a.val ≤ b.val)
  id a := ⟨le_rfl⟩
  comp f g := ⟨f.down.trans g.down⟩

instance (a b : OrdC) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton (PLift _))

theorem ordC_hom_eq {a b : OrdC} (f g : a ⟶ b) : f = g := Subsingleton.elim _ _

theorem ordC_not_total : ¬ IsTotal OrdC := by
  intro h
  haveI : (yoneda : OrdC ⥤ OrdCᵒᵖ ⥤ Type).IsRightAdjoint := h
  let adj := Adjunction.ofIsRightAdjoint (yoneda : OrdC ⥤ OrdCᵒᵖ ⥤ Type)
  let φ : OrdCᵒᵖ ⥤ Type := (Functor.const _).obj PUnit
  have := (adj.unit.app φ).app
    (Opposite.op (OrdC.mk (Order.succ ((yoneda : OrdC ⥤ OrdCᵒᵖ ⥤ Type).leftAdjoint.obj φ).val)))
    PUnit.unit
  have h3 := this.down
  exact (Order.lt_succ _).not_ge h3

theorem ordC_cocomplete (Φ : WeightClass.{0}) (hT : IsCocompleteFor Φ Type) :
    IsCocompleteFor Φ OrdC := by
  intro K _ φ hφ d
  by_cases hb : ∃ o : Ordinal.{0}, ∀ k : K, Nonempty (φ.obj (Opposite.op k)) → (d.obj k).val ≤ o
  · obtain ⟨o, ho⟩ := hb
    let S : Set Ordinal.{0} := {x | ∃ k : K, Nonempty (φ.obj (Opposite.op k)) ∧ (d.obj k).val = x}
    have hS : BddAbove S := ⟨o, by rintro _ ⟨k, hk, rfl⟩; exact ho k hk⟩
    refine ⟨OrdC.mk (sSup S),
      { app := fun k => TypeCat.ofHom (fun x =>
          (⟨le_csSup hS ⟨k.unop, ⟨x⟩, rfl⟩⟩ : d.obj k.unop ⟶ OrdC.mk (sSup S)))
        naturality := by intros; ext; apply ordC_hom_eq }, fun a => ⟨?_, ?_⟩⟩
    · intro g1 g2 _; exact Subsingleton.elim _ _
    · intro β
      refine ⟨⟨csSup_le' ?_⟩, ?_⟩
      · rintro _ ⟨k, ⟨x⟩, rfl⟩; exact (β.app (Opposite.op k) x).down
      · ext k x; apply ordC_hom_eq
  · exfalso
    push_neg at hb
    let D : K ⥤ Type :=
      { obj := fun k => Shrink.{0} (Set.Iio (d.obj k).val)
        map := fun f => TypeCat.ofHom (fun y => equivShrink _
          ⟨((equivShrink _).symm y).1, lt_of_lt_of_le ((equivShrink _).symm y).2 ((d.map f).down)⟩)
        map_id := by intros; ext; simp
        map_comp := by intros; ext; simp }
    obtain ⟨C, u, hu⟩ := hT K φ hφ D
    let α : Ordinal.{0} → (φ ⟶ D.op ⋙ yoneda.obj Prop) := fun o =>
      { app := fun k => TypeCat.ofHom (fun _ => TypeCat.ofHom (fun y => ((equivShrink _).symm y).1 = o))
        naturality := by
          intro Y Z g; ext x
          show @Eq (D.obj Z.unop ⟶ Prop) _ _
          ext y; simp [D] }
    have hinj : Function.Injective α := by
      intro o o' h
      obtain ⟨k, ⟨x⟩, hk⟩ := hb (max o o')
      have := congrArg (fun β : (φ ⟶ D.op ⋙ yoneda.obj Prop) =>
        (show D.obj k ⟶ Prop from β.app (Opposite.op k) x)
          (equivShrink _ ⟨o, lt_of_le_of_lt (le_max_left _ _) hk⟩)) h
      simpa [α] using this
    exact not_injective_of_ordinal (fun o => Function.surjInv (hu Prop).2 (α o))
      ((Function.injective_surjInv _).comp hinj)

end OMA.S_mo_444795

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444795.main) := by
  rintro ⟨Φ, hΦ⟩
  have hT := (hΦ Type).2 OMA.S_mo_444795.type_total
  exact OMA.S_mo_444795.ordC_not_total
    ((hΦ OMA.S_mo_444795.OrdC).1 (OMA.S_mo_444795.ordC_cocomplete Φ hT))
