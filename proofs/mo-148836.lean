import OMAStatements.S_mo_148836
open OMA.S_mo_148836
open CategoryTheory
universe u
namespace OMAAux_S_mo_148836
open CategoryTheory Opposite

universe v

def G (C : Type v) [SmallCategory C] : Idempotents.Karoubi C ⥤ OMA.S_mo_148836.KaroubiEnvelope C where
  obj P :=
    ⟨{ obj := fun Y => {f : Y.unop ⟶ P.X // f ≫ P.p = f}
       map := fun g => ↾(fun f => ⟨g.unop ≫ f.1, by rw [Category.assoc, f.2]⟩) },
     P.X, ⟨{ i := { app := fun _ => ↾(fun f => f.1) }
             r := { app := fun _ => ↾(fun f => ⟨f ≫ P.p, by rw [Category.assoc, P.idem]⟩) }
             retract := by
               ext Y f
               exact f.2 }⟩⟩
  map {P Q} φ := ObjectProperty.homMk
    { app := fun _ => ↾(fun f => ⟨f.1 ≫ φ.f, by rw [Category.assoc, Idempotents.Karoubi.comp_p]⟩)
      naturality := by
        intro X Y g
        ext f
        exact Category.assoc _ _ _ }
  map_id P := by
    apply ObjectProperty.hom_ext
    ext Y f
    exact f.2
  map_comp φ ψ := by
    apply ObjectProperty.hom_ext
    ext Y f
    exact (Category.assoc _ _ _).symm
theorem main_aux : ∀ (C : Type u) [SmallCategory C],
    Nonempty (((KaroubiEnvelope C)ᵒᵖ ⥤ Type u) ≌ (Cᵒᵖ ⥤ Type u))  := by
  intro C _
  have : (G C).Faithful := by
    constructor
    intro P Q φ ψ h
    have := congrArg (fun η => (η.hom.app (op P.X) ⟨P.p, P.idem⟩).1) h
    apply Idempotents.Karoubi.Hom.ext
    change P.p ≫ φ.f = P.p ≫ ψ.f at this
    simpa using this
  have : (G C).Full := by
    constructor
    intro P Q η
    have nat : ∀ (Y Z : C) (g : Y ⟶ Z) (f : Z ⟶ P.X) (hf : f ≫ P.p = f) (hg : (g ≫ f) ≫ P.p = g ≫ f),
        (η.hom.app (op Y) ⟨g ≫ f, hg⟩).1 = g ≫ (η.hom.app (op Z) ⟨f, hf⟩).1 := by
      intro Y Z g f hf hg
      have := ConcreteCategory.congr_hom (η.hom.naturality g.op) ⟨f, hf⟩
      exact congrArg Subtype.val this
    let e : (η.hom.app (op P.X) ⟨P.p, P.idem⟩).1 ≫ Q.p = (η.hom.app (op P.X) ⟨P.p, P.idem⟩).1 :=
      (η.hom.app (op P.X) ⟨P.p, P.idem⟩).2
    have key : ∀ (Y : C) (f : Y ⟶ P.X) (hf : f ≫ P.p = f),
        (η.hom.app (op Y) ⟨f, hf⟩).1 = f ≫ (η.hom.app (op P.X) ⟨P.p, P.idem⟩).1 := by
      intro Y f hf
      have := nat Y P.X f P.p P.idem (by rw [Category.assoc, P.idem])
      rw [← this]
      congr 2
      exact Subtype.ext hf.symm
    refine ⟨⟨(η.hom.app (op P.X) ⟨P.p, P.idem⟩).1, ?_⟩, ?_⟩
    · rw [e]
      exact (key P.X P.p P.idem).symm
    · apply ObjectProperty.hom_ext
      ext Y f
      exact Subtype.ext (key _ f.1 f.2).symm
  have : (G C).EssSurj := by
    constructor
    rintro ⟨F, c, ⟨h⟩⟩
    let p : c ⟶ c := yoneda.preimage (h.r ≫ h.i)
    have hp : yoneda.map p = h.r ≫ h.i := yoneda.map_preimage _
    have hpp : p ≫ p = p := by
      apply yoneda.map_injective
      rw [Functor.map_comp, hp, Category.assoc, h.retract_assoc]
    have happ : ∀ (Y : Cᵒᵖ) (f : Y.unop ⟶ c), f ≫ p = h.i.app Y (h.r.app Y f) := by
      intro Y f
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hp Y) f
    have hir : ∀ (Y : Cᵒᵖ) (x : F.obj Y), h.r.app Y (h.i.app Y x) = x := by
      intro Y x
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h.retract Y) x
    refine ⟨⟨c, p, hpp⟩, ⟨ObjectProperty.isoMk _ (NatIso.ofComponents (fun Y => Equiv.toIso
      { toFun := fun f => h.r.app Y f.1
        invFun := fun x => ⟨h.i.app Y x, by rw [happ, hir]⟩
        left_inv := fun f => Subtype.ext (by
          change h.i.app Y (h.r.app Y f.1) = f.1
          rw [← happ]; exact f.2)
        right_inv := fun x => hir Y x }) ?_)⟩⟩
    intro X Y g
    ext f
    exact ConcreteCategory.congr_hom (h.r.naturality g) f.1
  have : (G C).IsEquivalence := {}
  let E := (G C).asEquivalence
  have : IsIdempotentComplete (Type u) := by
    rw [Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent]
    intro X p _
    infer_instance
  refine ⟨E.op.symm.congrLeft.trans ?_⟩
  exact (((Functor.leftOpRightOpEquiv (Idempotents.Karoubi C) (Type u)).trans
    ((Idempotents.karoubiUniversal C (Type u)ᵒᵖ).symm.trans
      (Functor.leftOpRightOpEquiv C (Type u)).symm))).unop
end OMAAux_S_mo_148836

theorem OMA.solution : type_of% @OMA.S_mo_148836.main := by exact @OMAAux_S_mo_148836.main_aux
