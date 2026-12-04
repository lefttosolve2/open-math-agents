import OMAStatements.S_mo_355324

open CategoryTheory CategoryTheory.Limits OMA.S_mo_355324
universe u

section
variable {A : Type u} [SmallCategory A] [HasBinaryProducts A]
variable {F : A ⥤ Type u}

private theorem cls_eq {X : A} {x y : Term F X} (h : Rel F x y) : cls x = cls y :=
  @Quotient.sound _ (termSetoid F X) _ _ h

private noncomputable def evaluate {G : A ⥤ Type u} (η : F ⟶ G) (hG : RespectsProducts G) :
    {X : A} → Term F X → G.obj X
  | _, .gen x => η.app _ x
  | _, .app f x => G.map f (evaluate η hG x)
  | _, .pair x y => (Equiv.ofBijective (comparison G _ _) (hG _ _)).symm
      (evaluate η hG x, evaluate η hG y)

end

theorem OMA.solution : type_of% @OMA.S_mo_355324.main := by
  intro A _ _
  classical
  intro F
  have hp : RespectsProducts (reflected F) := by
    intro X Y
    constructor
    · intro z w e
      induction z using Quotient.inductionOn with
      | h z =>
        induction w using Quotient.inductionOn with
        | h w =>
          have el : Rel F (.app Limits.prod.fst z) (.app Limits.prod.fst w) :=
            Quotient.exact (congrArg Prod.fst e)
          have er : Rel F (.app Limits.prod.snd z) (.app Limits.prod.snd w) :=
            Quotient.exact (congrArg Prod.snd e)
          exact Quotient.sound ((Rel.eta z).symm.trans ((Rel.pair el er).trans (Rel.eta w)))
    · rintro ⟨x,y⟩
      induction x using Quotient.inductionOn with
      | h x =>
        induction y using Quotient.inductionOn with
        | h y =>
          refine ⟨cls (.pair x y), Prod.ext ?_ ?_⟩
          · exact cls_eq (Rel.fst x y)
          · exact cls_eq (Rel.snd x y)
  refine ⟨hp, ?_⟩
  intro G hG η
  let pG (X Y : A) := Equiv.ofBijective (comparison G X Y) (hG X Y)
  let val {X : A} (x : Term F X) := evaluate η hG x
  have vl (X Y : A) (x : G.obj X) (y : G.obj Y) :
      G.map (Limits.prod.fst : X ⨯ Y ⟶ X) ((pG X Y).symm (x,y)) = x :=
    congrArg Prod.fst ((pG X Y).apply_symm_apply (x,y))
  have vr (X Y : A) (x : G.obj X) (y : G.obj Y) :
      G.map (Limits.prod.snd : X ⨯ Y ⟶ Y) ((pG X Y).symm (x,y)) = y :=
    congrArg Prod.snd ((pG X Y).apply_symm_apply (x,y))
  have valRel : ∀ {X : A} {x y : Term F X}, Rel F x y → val x = val y := by
    intro X x y hr
    induction hr with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | app f _ ih => simpa [val, evaluate] using congrArg (fun x => G.map f x) ih
    | pair _ _ ih₁ ih₂ =>
        simp only [val, evaluate] at *
        rw [ih₁, ih₂]
    | ident x => simp [val, evaluate]
    | comp f g x => simp [val, evaluate]
    | @natural X Y f x =>
        exact (congrArg (fun a : F.obj X ⟶ G.obj Y => a x) (η.naturality f)).symm
    | fst x y => simpa [val, evaluate, pG] using vl _ _ (val x) (val y)
    | snd x y => simpa [val, evaluate, pG] using vr _ _ (val x) (val y)
    | eta z =>
        change (pG _ _).symm ((pG _ _) (val z)) = val z
        exact (pG _ _).symm_apply_apply (val z)
  let h : reflected F ⟶ G :=
    { app := fun _ => TypeCat.ofHom (Quotient.lift val (fun _ _ e => valRel e))
      naturality := by
        intro X Y f
        ext x
        induction x using Quotient.inductionOn with
        | h x => rfl }
  refine ⟨h, ?_, ?_⟩
  · ext X x
    rfl
  · intro k hk
    have hgen (X : A) (x : F.obj X) : k.app X (cls (.gen x)) = η.app X x :=
      congrArg (fun f : F ⟶ G => f.app X x) hk
    have happ {X Y : A} (f : X ⟶ Y) (x : Term F X) :
        k.app Y (cls (.app f x)) = G.map f (k.app X (cls x)) :=
      congrArg (fun a : (reflected F).obj X ⟶ G.obj Y => a (cls x)) (k.naturality f)
    have parts : ∀ {X : A} (x : Term F X), k.app X (cls x) = val x := by
      intro X x
      induction x with
      | gen x => exact hgen _ x
      | app f x ih => exact (happ f x).trans (congrArg (G.map f) ih)
      | pair x y ih₁ ih₂ =>
          apply (hG _ _).1
          apply Prod.ext
          · change G.map Limits.prod.fst (k.app _ (cls (.pair x y))) = _
            rw [← happ Limits.prod.fst (.pair x y)]
            exact (congrArg (fun z => k.app _ z) (cls_eq (Rel.fst x y))).trans
              (ih₁.trans (vl _ _ (val x) (val y)).symm)
          · change G.map Limits.prod.snd (k.app _ (cls (.pair x y))) = _
            rw [← happ Limits.prod.snd (.pair x y)]
            exact (congrArg (fun z => k.app _ z) (cls_eq (Rel.snd x y))).trans
              (ih₂.trans (vr _ _ (val x) (val y)).symm)
    ext X x
    induction x using Quotient.inductionOn with
    | h x => exact parts x
