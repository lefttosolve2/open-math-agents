import OMAStatements.S_mo_466698

open OMA.S_mo_466698 CategoryTheory

private theorem DoubleFunctor.ext {D E : StrictDoubleCat} {F G : DoubleFunctor D E}
    (hobj : F.obj = G.obj)
    (hV : ∀ a b (u : @D.vCat.Hom a b), HEq (F.mapV u) (G.mapV u))
    (hH : ∀ a b (f : @D.hCat.Hom a b), HEq (F.mapH f) (G.mapH f))
    (hC : ∀ a b c d (f : @D.hCat.Hom a b) (g : @D.hCat.Hom c d) (u : @D.vCat.Hom a c) (v : @D.vCat.Hom b d)
      (α : D.Cell f g u v), HEq (F.mapCell α) (G.mapCell α)) : F = G := by
  rcases F with ⟨obj₁, mV₁, mH₁, mC₁, _, _, _, _, _, _, _, _⟩
  rcases G with ⟨obj₂, mV₂, mH₂, mC₂, _, _, _, _, _, _, _, _⟩
  dsimp only at hobj
  subst hobj
  have hV' : @mV₁ = @mV₂ := by funext a b u; exact eq_of_heq (hV a b u)
  have hH' : @mH₁ = @mH₂ := by funext a b f; exact eq_of_heq (hH a b f)
  subst hV' hH'
  have hC' : @mC₁ = @mC₂ := by
    funext a b c d f g u v α; exact eq_of_heq (hC a b c d f g u v α)
  subst hC'
  rfl

private theorem ESDoubleFunctor.ext {D E : EdgeSymDoubleCat} {F G : ESDoubleFunctor D E}
    (h : F.toDoubleFunctor = G.toDoubleFunctor) : F = G := by
  cases F; cases G; cases h; rfl

private def liftESFunctor (D : EdgeSymDoubleCat) (C : Cat.{0, 0})
    (F : edgeFunctor.obj D ⥤ C) : D ⟶ sqFunctor.obj C where
  obj := F.obj
  mapV := F.map
  mapH {a b} f := F.map (D.edgeIso.symm f)
  mapCell _ := PUnit.unit
  mapV_id := F.map_id
  mapV_comp := F.map_comp
  mapH_id a := by
    change F.map (D.edgeIso.symm (D.hCat.id a)) = 𝟙 (F.obj a)
    rw [← D.edgeIso_id a, Equiv.symm_apply_apply]
    exact F.map_id a
  mapH_comp {a b c} f g := by
    change F.map (D.edgeIso.symm (D.hCat.comp f g)) =
      F.map (D.edgeIso.symm f) ≫ F.map (D.edgeIso.symm g)
    have hcomp : D.hCat.comp f g =
        D.edgeIso (D.vCat.comp (D.edgeIso.symm f) (D.edgeIso.symm g)) := by
      rw [D.edgeIso_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hcomp, Equiv.symm_apply_apply]
    exact F.map_comp (D.edgeIso.symm f) (D.edgeIso.symm g)
  mapCell_vid _ := HEq.rfl
  mapCell_vcomp _ _ := HEq.rfl
  mapCell_hid _ := HEq.rfl
  mapCell_hcomp _ _ := HEq.rfl
  map_edgeIso u := by
    change F.map (D.edgeIso.symm (D.edgeIso u)) = F.map u
    rw [Equiv.symm_apply_apply]

private theorem heq_of_eqToHom_conj {C : Type*} [Category C] {a a' b b' : C}
    (ha : a = a') (hb : b = b') (f : a ⟶ b) (g : a' ⟶ b')
    (h : f = eqToHom ha ≫ g ≫ eqToHom hb.symm) : HEq f g := by
  subst ha hb
  simpa using h

private theorem liftESFunctor_unique (D : EdgeSymDoubleCat) (C : Cat.{0, 0})
    (F : edgeFunctor.obj D ⥤ C)
    (Φ : D ⟶ sqFunctor.obj C) (hΦ : (edgeFunctor.map Φ).toFunctor = F) :
    Φ = liftESFunctor D C F := by
  apply ESDoubleFunctor.ext
  have hobj : Φ.obj = F.obj := by
    funext a
    exact Functor.congr_obj hΦ a
  apply DoubleFunctor.ext hobj
  · intro a b u
    have hhom := Functor.congr_hom hΦ u
    exact heq_of_eqToHom_conj (Functor.congr_obj hΦ a) (Functor.congr_obj hΦ b) _ _ hhom
  · intro a b f
    have hiso : Φ.mapH f = Φ.mapV (D.edgeIso.symm f) := by
      have h := Φ.map_edgeIso (D.edgeIso.symm f)
      dsimp [sqFunctor, sqDoubleCat] at h
      rw [Equiv.apply_symm_apply] at h
      exact h
    rw [hiso]
    have hhom := Functor.congr_hom hΦ (D.edgeIso.symm f)
    exact heq_of_eqToHom_conj (Functor.congr_obj hΦ a) (Functor.congr_obj hΦ b) _ _ hhom
  · intro _ _ _ _ _ _ _ _ _
    exact HEq.rfl

private def edgeAdjunction : edgeFunctor ⊣ sqFunctor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun D C =>
        { toFun := fun F => liftESFunctor D C F.toFunctor
          invFun := fun Φ => edgeFunctor.map Φ
          left_inv := fun _ => rfl
          right_inv := fun Φ => (liftESFunctor_unique D C (edgeFunctor.map Φ).toFunctor Φ rfl).symm }
      homEquiv_naturality_left_symm := fun {D' D C} G Φ => rfl
      homEquiv_naturality_right := fun {D C C'} F G => by
        apply ESDoubleFunctor.ext
        apply DoubleFunctor.ext rfl
        · intro _ _ _; exact HEq.rfl
        · intro _ _ _; exact HEq.rfl
        · intro _ _ _ _ _ _ _ _ _; exact HEq.rfl }

private def TwoArrowHom : Bool → Bool → Type 0
  | false, false => PUnit
  | true, true => PUnit
  | false, true => Fin 2
  | true, false => Empty

private def twoArrowId : ∀ a : Bool, TwoArrowHom a a
  | false => PUnit.unit
  | true => PUnit.unit

private def twoArrowComp : ∀ {a b c : Bool}, TwoArrowHom a b → TwoArrowHom b c → TwoArrowHom a c
  | false, false, false, _, _ => PUnit.unit
  | false, false, true, _, f => f
  | false, true, true, f, _ => f
  | true, true, true, _, _ => PUnit.unit
  | false, true, false, _, g => Empty.elim g
  | true, false, false, f, _ => Empty.elim f
  | true, false, true, f, _ => Empty.elim f
  | true, true, false, _, g => Empty.elim g

private instance twoArrowCatInst : Category.{0, 0} Bool where
  Hom := TwoArrowHom
  id := twoArrowId
  comp := twoArrowComp
  id_comp {a b} f := by cases a <;> cases b <;> cases f <;> rfl
  comp_id {a b} f := by cases a <;> cases b <;> cases f <;> rfl
  assoc {a b c d} f g h := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> cases g <;> cases h <;> rfl

private def twoArrowCat : Cat.{0, 0} := @Cat.of Bool twoArrowCatInst

private theorem no_comSq_retraction :
    ¬ ∃ (Φ : sqDoubleCat twoArrowCat ⟶ comSqDoubleCat twoArrowCat),
      Φ.toVFunctor = 𝟭 twoArrowCat := by
  rintro ⟨Φ, hΦ⟩
  let _ : Category (sqDoubleCat twoArrowCat).Obj := twoArrowCat.str
  let _ : Category (comSqDoubleCat twoArrowCat).Obj := twoArrowCat.str
  let f0 : @twoArrowCatInst.Hom false true := (0 : Fin 2)
  let f1 : @twoArrowCatInst.Hom false true := (1 : Fin 2)
  let α : (sqDoubleCat twoArrowCat).Cell f0 f1 (twoArrowCatInst.id false) (twoArrowCatInst.id true) :=
    PUnit.unit
  have hcomm := (Φ.mapCell α).down
  change Φ.mapH f0 ≫ Φ.mapV (twoArrowCatInst.id true) =
    Φ.mapV (twoArrowCatInst.id false) ≫ Φ.mapH f1 at hcomm
  have hvidF : Φ.mapV (twoArrowCatInst.id false) = 𝟙 (Φ.obj (false : twoArrowCat)) :=
    Φ.mapV_id (false : twoArrowCat)
  have hvidT : Φ.mapV (twoArrowCatInst.id true) = 𝟙 (Φ.obj (true : twoArrowCat)) :=
    Φ.mapV_id (true : twoArrowCat)
  rw [hvidF, hvidT] at hcomm
  erw [Category.comp_id, Category.id_comp] at hcomm
  have h0 : Φ.mapH f0 = Φ.mapV f0 := Φ.map_edgeIso f0
  have h1 : Φ.mapH f1 = Φ.mapV f1 := Φ.map_edgeIso f1
  rw [h0, h1] at hcomm
  have hf0 := Functor.congr_hom hΦ f0
  have hf1 := Functor.congr_hom hΦ f1
  dsimp [DoubleFunctor.toVFunctor] at hf0 hf1
  rw [hf0, hf1] at hcomm
  have h01 : f0 = f1 := by
    have hL := (cancel_epi (eqToHom (Functor.congr_obj hΦ false))).mp hcomm
    exact (cancel_mono (eqToHom (Functor.congr_obj hΦ true).symm)).mp hL
  exact absurd (congrArg Fin.val h01) (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_466698.main := by
  refine ⟨⟨edgeAdjunction⟩, ?_, twoArrowCat, no_comSq_retraction⟩
  intro D C F
  exact ⟨{
    default := ⟨liftESFunctor D C F, rfl⟩
    uniq := fun ⟨Φ, hΦ⟩ => Subtype.ext (liftESFunctor_unique D C F Φ hΦ)
  }⟩
