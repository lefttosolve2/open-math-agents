import OMAStatements.S_mo_35683
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.EpiMono

open OMA.S_mo_35683 CategoryTheory CategoryTheory.Limits
namespace Proof_S_mo_35683
variable {D : SmallCat}

private lemma forget_epi {C : SmallCat} (F : C ⥤ SmallCat) :
    Epi (Grothendieck.forget F).toCatHom ↔ ∀ c, Nonempty (F.obj c) := by
  constructor
  · intro h c
    classical
    let L : C ⥤ Codiscrete Bool := Codiscrete.functor (fun x => decide (Nonempty (F.obj x)))
    let R : C ⥤ Codiscrete Bool := Codiscrete.functor (fun _ => true)
    have he : (Grothendieck.forget F).toCatHom ≫ L.toCatHom =
        (Grothendieck.forget F).toCatHom ≫ R.toCatHom := by
      apply Cat.Hom.ext
      refine Functor.ext (fun x => ?_) (fun _ _ _ => rfl)
      exact congrArg Codiscrete.mk (decide_eq_true (show Nonempty (F.obj x.base) from ⟨x.fiber⟩))
    have hl := (cancel_epi (Grothendieck.forget F).toCatHom).mp he
    exact of_decide_eq_true (congrArg (fun f : C ⟶ Cat.of (Codiscrete Bool) =>
      (f.toFunctor.obj c).as) hl)
  · intro h
    constructor
    intro B U V he
    have he' : Grothendieck.forget F ⋙ U.toFunctor =
        Grothendieck.forget F ⋙ V.toFunctor := congrArg Cat.Hom.toFunctor he
    apply Cat.Hom.ext
    refine Functor.hext ?_ ?_
    · intro c
      exact Functor.congr_obj he' ⟨c,(h c).some⟩
    · intro c d f
      let x : Grothendieck F := ⟨c,(h c).some⟩
      exact Functor.hcongr_hom he' (x.toTransport f)

private lemma epic (M : Model D) : Epi (proj M) ↔ ∀ c, Nonempty (M.diagram.obj c) := by
  rw [← forget_epi M.diagram]
  exact epi_comp_iff_of_epi M.mark.hom (Grothendieck.forget M.diagram).toCatHom

private lemma unique (M : Model D) (h : ∀ c, Nonempty (M.diagram.obj c)) (N : Model D) :
    Subsingleton (M ⟶ N) := by
  have he := (epic M).mpr h
  constructor
  intro f g
  exact Subtype.ext ((cancel_epi (proj M)).mp (f.property.trans g.property.symm))

private lemma fiber_test (M : Model D) :
    Thin M ↔ (Grothendieck.forget M.diagram).Faithful := by
  constructor
  · intro h
    constructor
    intro X Y f g he
    exact Grothendieck.ext f g he ((h Y.base _ _).elim _ _)
  · intro h c x y
    constructor
    intro f g
    apply (Grothendieck.ι M.diagram c).map_injective
    exact h.map_injective rfl

private lemma via_iso {A B C : SmallCat} (i : A ≅ B) (p : B ⟶ C) :
    (i.hom ≫ p).toFunctor.Faithful ↔ p.toFunctor.Faithful := by
  have he : i.inv.toFunctor ⋙ i.hom.toFunctor = 𝟭 B := congrArg Cat.Hom.toFunctor i.inv_hom_id
  have he' : i.hom.toFunctor ⋙ i.inv.toFunctor = 𝟭 A := congrArg Cat.Hom.toFunctor i.hom_inv_id
  have hi := he.faithful_of_comp
  have hi' := he'.faithful_of_comp
  constructor
  · intro h
    have hh : i.inv.toFunctor ⋙ (i.hom ≫ p).toFunctor = p.toFunctor := by
      change (i.inv ≫ i.hom ≫ p).toFunctor = _
      rw [← Category.assoc, i.inv_hom_id, Category.id_comp]
    rw [← hh]
    exact inferInstance
  · intro h
    change (i.hom.toFunctor ⋙ p.toFunctor).Faithful
    exact inferInstance

private lemma thin (M : Model D) : Thin M ↔ (proj M).toFunctor.Faithful := by
  exact (fiber_test M).trans (via_iso (C := M.base) M.mark (Grothendieck.forget M.diagram).toCatHom).symm

private lemma finer (M N : Model D) (f : M ⟶ N) (h : Thin N) : Thin M := by
  have hN := (thin N).mp h
  have he : (proj M).toFunctor ⋙ f.val.toFunctor = (proj N).toFunctor :=
    congrArg Cat.Hom.toFunctor f.property
  exact (thin M).mpr he.faithful_of_comp

private lemma sets (M : Model D) :
    (∀ c, IsDiscrete (M.diagram.obj c)) ↔ Thin M ∧ EndsAtTransport M := by
  constructor
  · intro h
    refine ⟨fun c => (h c).subsingleton, ?_⟩
    intro X Y f
    exact (h Y.base).eq_of_hom f.fiber
  · rintro ⟨h,he⟩ c
    refine ⟨h c, ?_⟩
    intro x y f
    have hm := he ((Grothendieck.ι M.diagram c).map f)
    change (M.diagram.map (𝟙 c)).toFunctor.obj x = y at hm
    rw [M.diagram.map_id] at hm
    exact hm

private lemma separates (M : Model D) (h : Thin M) :
    M.diagram.Faithful ↔ Separates M := by
  constructor
  · intro hf c d f g he
    apply hf.map_injective
    apply Cat.Hom.ext
    exact Functor.ext he (fun _ _ _ => (h d _ _).elim _ _)
  · intro hs
    constructor
    intro c d f g he
    exact hs f g (fun x => Functor.congr_obj (congrArg Cat.Hom.toFunctor he) x)

private lemma initial (D : SmallCat) :
    ∃ e : D ≅ Cat.of (Grothendieck (fine D)),
      Nonempty (IsInitial (⟨D,fine D,e⟩ : Model D)) := by
  let up : D ⥤ Grothendieck (fine D) :=
    { obj := fun c => ⟨c, (⟨()⟩ : Discrete Unit)⟩
      map := fun f => ⟨f, 𝟙 _⟩
      map_id := fun c => rfl
      map_comp := fun f g => rfl }
  let e : D ≅ Cat.of (Grothendieck (fine D)) :=
    ⟨up.toCatHom, (Grothendieck.forget (fine D)).toCatHom, rfl, rfl⟩
  let I : Model D := ⟨D,fine D,e⟩
  refine ⟨e, ⟨IsInitial.ofUniqueHom (X := I) ?_ ?_⟩⟩
  · intro M
    exact ⟨proj M, Category.id_comp _⟩
  · intro M f
    exact Subtype.ext ((Category.id_comp f.val).symm.trans f.property)

private lemma terminal (D : SmallCat) :
    ∃ e : D ≅ Cat.of (Grothendieck (coarse D)),
      Nonempty (IsTerminal (⟨pt,coarse D,e⟩ : Model D)) := by
  let up : D ⥤ Grothendieck (coarse D) :=
    { obj := fun c => ⟨(⟨()⟩ : Discrete Unit),c⟩
      map := fun f => ⟨𝟙 _,f⟩
      map_id := fun c => rfl
      map_comp := by
        intro a b c f g
        apply Grothendieck.ext
        · rfl
        · rfl }
  let down : Grothendieck (coarse D) ⥤ D :=
    { obj := fun c => c.fiber
      map := fun f => f.fiber
      map_id := fun c => rfl
      map_comp := by
        intro X Y Z f g
        exact Category.id_comp (f.fiber ≫ g.fiber) }
  let e : D ≅ Cat.of (Grothendieck (coarse D)) :=
    ⟨up.toCatHom, down.toCatHom, rfl, rfl⟩
  let T : Model D := ⟨pt,coarse D,e⟩
  have ht : IsTerminal T.base := Cat.isTerminalDiscretePUnit
  refine ⟨e, ⟨IsTerminal.ofUniqueHom (Y := T) ?_ ?_⟩⟩
  · intro M
    exact ⟨ht.from M.base, ht.hom_ext _ _⟩
  · intro M f
    exact Subtype.ext (ht.hom_ext _ _)

-- Compare any lift with one whose source was chosen once for each base
-- object. Use composable such lifts to deduce functoriality.
private lemma factor {C B : SmallCat} (F : C ⥤ SmallCat) (U : Grothendieck F ⥤ B)
    (hn : ∀ c, Nonempty (F.obj c)) :
    ConstantAbove F U ↔ ∃ L : C ⥤ B, Grothendieck.forget F ⋙ L = U := by
  constructor
  · rintro ⟨h,hf⟩
    let s := fun c => (hn c).some
    let X : C → Grothendieck F := fun c => ⟨c,s c⟩
    let m : ∀ {c d : C}, (c ⟶ d) → (U.obj (X c) ⟶ U.obj (X d)) :=
      fun {c d} a => U.map ((X c).toTransport a) ≫
        eqToHom (h d ((F.map a).toFunctor.obj (s c)) (s d))
    have he : ∀ (P Q : Grothendieck F) (f : P ⟶ Q),
        m f.base = eqToHom (h P.base (s P.base) P.fiber) ≫ U.map f ≫
          eqToHom (h Q.base Q.fiber (s Q.base)) := by
      rintro ⟨c,x⟩ ⟨d,y⟩ ⟨a,g⟩
      let z := (F.map a).toFunctor.obj (s c)
      change U.map (arrow F a (s c) z (𝟙 z)) ≫ eqToHom (h d z (s d)) =
        eqToHom (h c (s c) x) ≫ U.map (arrow F a x y g) ≫ eqToHom (h d y (s d))
      rw [hf c d a (s c) x z y (𝟙 z) g]
      simp [Category.assoc]
    let L : C ⥤ B :=
      { obj := fun c => U.obj (X c)
        map := fun a => m a
        map_id := by
          intro c
          change m (Grothendieck.Hom.base (𝟙 (X c))) = _
          rw [he]
          simp [X]
        map_comp := by
          intro c d e a b
          let f := (X c).toTransport a
          let g := ((X c).transport a).toTransport b
          change m (Grothendieck.Hom.base (f ≫ g)) = m f.base ≫ m g.base
          rw [he, he _ _ f, he _ _ g]
          simp [Category.assoc] }
    refine ⟨L,Functor.ext (fun P => h P.base (s P.base) P.fiber) ?_⟩
    exact fun P Q f => he P Q f
  · rintro ⟨L,rfl⟩
    refine ⟨fun _ _ _ => rfl, ?_⟩
    intro c d a x x' y y' g g'
    change L.map a = 𝟙 _ ≫ L.map a ≫ 𝟙 _
    simp

private lemma rebase {A B C E : SmallCat} (i : A ≅ B)
    (u : B ⟶ C) (v : A ⟶ E) (t : C ⟶ E) :
    (i.hom ≫ u) ≫ t = v ↔ u ≫ t = i.inv ≫ v := by
  rw [Category.assoc]
  constructor
  · intro h
    rw [← h, ← Category.assoc, i.inv_hom_id, Category.id_comp]
  · intro h
    rw [h, ← Category.assoc, i.hom_inv_id, Category.id_comp]

private lemma criterion (M : Model D) (h : ∀ c, Nonempty (M.diagram.obj c)) (N : Model D) :
    Nonempty (M ⟶ N) ↔ ConstantAbove M.diagram (M.mark.inv ≫ proj N).toFunctor := by
  refine Iff.trans ?_ (factor (B := N.base) M.diagram (M.mark.inv ≫ proj N).toFunctor h).symm
  constructor
  · rintro ⟨f⟩
    refine ⟨f.val.toFunctor, ?_⟩
    have he : (Grothendieck.forget M.diagram).toCatHom ≫ f.val = M.mark.inv ≫ proj N :=
      (rebase M.mark (Grothendieck.forget M.diagram).toCatHom (proj N) f.val).mp f.property
    exact congrArg Cat.Hom.toFunctor he
  · rintro ⟨L,hL⟩
    have he : (Grothendieck.forget M.diagram).toCatHom ≫ L.toCatHom = M.mark.inv ≫ proj N :=
      Cat.Hom.ext hL
    exact ⟨⟨L.toCatHom, (rebase M.mark (Grothendieck.forget M.diagram).toCatHom
      (proj N) L.toCatHom).mpr he⟩⟩

end Proof_S_mo_35683
open Proof_S_mo_35683

theorem OMA.solution : type_of% @OMA.S_mo_35683.main := by
  intro D
  refine ⟨⟨initial D, terminal D⟩, ?_⟩
  intro M
  exact ⟨epic M, unique M, criterion M, thin M, finer M, sets M, separates M⟩
