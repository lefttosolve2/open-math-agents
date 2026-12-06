import OMAStatements.S_mo_369948

open CategoryTheory Limits Opposite

namespace OMA.MO369948

variable {A B : Type} [SmallCategory A] [Category.{0} B]

lemma fwd (i : A ⥤ B) (b : B) (L' : B ⥤ Type) (α : i ⋙ coyoneda.obj (op b) ⟶ i ⋙ L')
    [L'.IsLeftKanExtension α] (φ : L' ≅ coyoneda.obj (op b)) :
    ∃ a : A, Nonempty (Retract b (i.obj a)) := by
  have hL := Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension L' α
  obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit (hL b) (φ.inv.app b (𝟙 b))
  refine ⟨j.left, ⟨⟨φ.hom.app _ (α.app j.left y), j.hom, ?_⟩⟩⟩
  have hy' : L'.map j.hom (α.app j.left y) = φ.inv.app b (𝟙 b) := hy
  have h1 := congrArg (fun t => φ.hom.app b t) hy'
  simp only [Iso.inv_hom_id_app_apply] at h1
  rw [NatTrans.naturality_apply] at h1
  exact h1

def bwdPw (i : A ⥤ B) [i.Full] (b : B) (a : A) (R : Retract b (i.obj a)) :
    (Functor.LeftExtension.mk (coyoneda.obj (op b))
      (𝟙 (i ⋙ coyoneda.obj (op b)))).IsPointwiseLeftKanExtension := fun c =>
  { desc := fun s => TypeCat.ofHom (fun v : b ⟶ c =>
        s.ι.app (CostructuredArrow.mk (R.r ≫ v)) R.i)
    fac := by
      intro s j
      ext u
      have hw : i.map (i.preimage (R.r ≫ u)) ≫ j.hom = R.r ≫ u ≫ j.hom := by
        rw [Functor.map_preimage]
        exact Category.assoc _ _ _
      have h := congrArg (fun f => f R.i) (s.w (CostructuredArrow.homMk (i.preimage (R.r ≫ u)) hw :
        CostructuredArrow.mk (R.r ≫ u ≫ j.hom) ⟶ j))
      have h4 : s.ι.app j (R.i ≫ i.map (i.preimage (R.r ≫ u))) =
          s.ι.app (CostructuredArrow.mk (R.r ≫ u ≫ j.hom)) R.i := h
      have e : (R.i ≫ i.map (i.preimage (R.r ≫ u)) : b ⟶ i.obj j.left) = u := by
        rw [Functor.map_preimage]
        exact R.retract_assoc _
      exact (Eq.trans (congrArg (ConcreteCategory.hom (s.ι.app j)) e).symm h4).symm
    uniq := by
      intro s m hm
      ext v
      have h := congrArg (fun f => f R.i) (hm (CostructuredArrow.mk (R.r ≫ v)))
      have h2 : m (R.i ≫ R.r ≫ v) = s.ι.app (CostructuredArrow.mk (R.r ≫ v)) R.i := h
      have e : (R.i ≫ R.r ≫ v : b ⟶ c) = v := R.retract_assoc _
      exact Eq.trans (congrArg (ConcreteCategory.hom m) e).symm h2 }

lemma part1 (i : A ⥤ B) [i.Full] (b : B) (L' : B ⥤ Type)
    (α : i ⋙ coyoneda.obj (op b) ⟶ i ⋙ L') [L'.IsLeftKanExtension α] :
    Nonempty (L' ≅ coyoneda.obj (op b)) ↔ ∃ a : A, Nonempty (Retract b (i.obj a)) := by
  constructor
  · rintro ⟨φ⟩
    exact fwd i b L' α φ
  · rintro ⟨a, ⟨R⟩⟩
    have : (coyoneda.obj (op b)).IsLeftKanExtension (𝟙 (i ⋙ coyoneda.obj (op b))) :=
      (bwdPw i b a R).isLeftKanExtension
    exact ⟨Functor.leftKanExtensionUnique L' α (coyoneda.obj (op b)) (𝟙 _)⟩

def coc (i : A ⥤ B) (b c : B)
    (s : Cone (StructuredArrow.proj c i ⋙ i ⋙ coyoneda.obj (op b))) (x : s.pt) :
    Cocone (CostructuredArrow.proj i.op (op c) ⋙ i.op) where
  pt := op b
  ι :=
    { app := fun j => (s.π.app (StructuredArrow.mk j.hom.unop) x).op
      naturality := by
        intro j j' φ
        have hw : j'.hom.unop ≫ i.map φ.left.unop = j.hom.unop := by
          simpa using congrArg Quiver.Hom.unop (CostructuredArrow.w φ)
        have h := congrArg (fun f => f x) (s.w (StructuredArrow.homMk φ.left.unop hw :
          StructuredArrow.mk j'.hom.unop ⟶ StructuredArrow.mk j.hom.unop))
        have h2 : s.π.app (StructuredArrow.mk j'.hom.unop) x ≫ i.map φ.left.unop =
            s.π.app (StructuredArrow.mk j.hom.unop) x := h
        apply Quiver.Hom.unop_inj
        show s.π.app (StructuredArrow.mk j'.hom.unop) x ≫ i.map φ.left.unop =
          𝟙 b ≫ s.π.app (StructuredArrow.mk j.hom.unop) x
        rw [Category.id_comp]
        exact h2 }

noncomputable def part2Pw (i : A ⥤ B) [i.op.IsDense] (b : B) :
    (Functor.RightExtension.mk (coyoneda.obj (op b))
      (𝟙 (i ⋙ coyoneda.obj (op b)))).IsPointwiseRightKanExtension := fun c =>
  { lift := fun s => TypeCat.ofHom (fun x => ((i.op.denseAt (op c)).desc (coc i b c s x)).unop)
    fac := by
      intro s j
      rcases j with ⟨⟨⟨⟩⟩, r, f⟩
      ext x
      have h := congrArg Quiver.Hom.unop ((i.op.denseAt (op c)).fac (coc i b c s x)
        (CostructuredArrow.mk (f.op : i.op.obj (op r) ⟶ op c)))
      have h3 : ((i.op.denseAt (op c)).desc (coc i b c s x)).unop ≫ (f ≫ 𝟙 _) =
          s.π.app (StructuredArrow.mk f) x := h
      have e : (f ≫ 𝟙 (i.obj r) : c ⟶ i.obj r) = f := Category.comp_id _
      exact (congrArg (fun g => ((i.op.denseAt (op c)).desc (coc i b c s x)).unop ≫ g) e).symm.trans h3
    uniq := by
      intro s m hm
      ext x
      let mx : b ⟶ c := m x
      change mx = ((i.op.denseAt (op c)).desc (coc i b c s x)).unop
      apply Quiver.Hom.op_inj
      apply (i.op.denseAt (op c)).hom_ext
      intro J
      refine Eq.trans ?_ ((i.op.denseAt (op c)).fac (coc i b c s x) J).symm
      have h2 : mx ≫ J.hom.unop = s.π.app (StructuredArrow.mk J.hom.unop) x :=
        congrArg (fun g => g x) (hm (StructuredArrow.mk J.hom.unop))
      apply Quiver.Hom.unop_inj
      show mx ≫ (J.hom.unop ≫ 𝟙 _) = s.π.app (StructuredArrow.mk J.hom.unop) x
      exact (congrArg (fun g => mx ≫ g) (Category.comp_id _)).trans h2 }

lemma part2 (i : A ⥤ B) [i.op.IsDense] (b : B) (R' : B ⥤ Type)
    (α : i ⋙ R' ⟶ i ⋙ coyoneda.obj (op b)) [R'.IsRightKanExtension α] :
    Nonempty (R' ≅ coyoneda.obj (op b)) := by
  have : (coyoneda.obj (op b)).IsRightKanExtension (𝟙 (i ⋙ coyoneda.obj (op b))) :=
    (part2Pw i b).isRightKanExtension
  exact ⟨Functor.rightKanExtensionUnique R' α (coyoneda.obj (op b)) (𝟙 _)⟩

end OMA.MO369948

theorem OMA.solution : type_of% @OMA.S_mo_369948.main := by
  refine ⟨?_, ?_⟩
  · intro A B _ _ i _ _ b L' α _
    exact OMA.MO369948.part1 i b L' α
  · intro A B _ _ i _ _ _ b R' α _
    exact OMA.MO369948.part2 i b R' α
