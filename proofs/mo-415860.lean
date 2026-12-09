import OMAStatements.S_mo_415860

namespace OMA.Codensity415860

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open OMA.S_mo_415860

noncomputable section

universe u v u' v'
variable {A : Type u'} {B : Type u} [Category.{v'} A] [Category.{v} B]

private lemma action_ext {F : A ⥤ B} {T : CategoryTheory.Monad B}
    {a b : Action T F} (h : a.α = b.α) : a = b := by
  cases a
  cases b
  cases h
  rfl

private def actionFromHom {S T : CategoryTheory.Monad B} (h : S ⟶ T) :
    Action S T.forget where
  α :=
    { app := fun X => h.app X.A ≫ X.a
      naturality := by
        intro X Y f
        exact ((CategoryTheory.Monad.algebraFunctorOfMonadHom h).map f).h }
  unit X := ((CategoryTheory.Monad.algebraFunctorOfMonadHom h).obj X).unit
  mult X := ((CategoryTheory.Monad.algebraFunctorOfMonadHom h).obj X).assoc

private def actionHom {F : A ⥤ B} {S T : CategoryTheory.Monad B} (a : Action T F)
    [T.toFunctor.IsRightKanExtension a.α] (c : Action S F) : S ⟶ T := by
  let h := T.toFunctor.liftOfIsRightKanExtension a.α S.toFunctor c.α
  have ha (X : A) : h.app (F.obj X) ≫ a.α.app X = c.α.app X :=
    T.toFunctor.liftOfIsRightKanExtension_fac_app a.α S.toFunctor c.α X
  refine { toNatTrans := h, app_η := ?_, app_μ := ?_ }
  · intro Y
    have H : S.η ≫ h = T.η := by
      apply T.toFunctor.hom_ext_of_isRightKanExtension a.α
      ext X
      change (S.η.app (F.obj X) ≫ h.app (F.obj X)) ≫ a.α.app X =
        T.η.app (F.obj X) ≫ a.α.app X
      rw [Category.assoc, ha, c.unit, a.unit]
    exact NatTrans.congr_app H Y
  · intro Y
    let rhs : S.toFunctor ⋙ S.toFunctor ⟶ T.toFunctor :=
      (whiskerRight h S.toFunctor ≫ whiskerLeft T.toFunctor h) ≫ T.μ
    have H : S.μ ≫ h = rhs := by
      apply T.toFunctor.hom_ext_of_isRightKanExtension a.α
      ext X
      let x := F.obj X
      let ax : T.obj x ⟶ x := a.α.app X
      let cx : S.obj x ⟶ x := c.α.app X
      have he : h.app x ≫ ax = cx := ha X
      have hm : T.μ.app x ≫ ax = T.map ax ≫ ax := a.mult X
      have hc : S.μ.app x ≫ cx = S.map cx ≫ cx := c.mult X
      have hn : S.map ax ≫ h.app x ≫ ax = h.app (T.obj x) ≫ T.map ax ≫ ax :=
        h.naturality_assoc ax ax
      change (S.μ.app x ≫ h.app x) ≫ ax =
        ((S.map (h.app x) ≫ h.app (T.obj x)) ≫ T.μ.app x) ≫ ax
      calc
        _ = S.map cx ≫ cx := by rw [Category.assoc, he, hc]
        _ = S.map (h.app x) ≫ S.map ax ≫ h.app x ≫ ax := by
          rw [← he, S.toFunctor.map_comp, Category.assoc]
        _ = _ := by simp only [Category.assoc, hn, hm]
    exact NatTrans.congr_app H Y

private def recoverAction {S T : CategoryTheory.Monad B}
    (c : Action S T.forget) : S.toFunctor ⟶ T.toFunctor where
  app X := S.map (T.η.app X) ≫ c.α.app (T.free.obj X)
  naturality := by
    intro X Y f
    let cx : S.obj (T.obj X) ⟶ T.obj X := c.α.app (T.free.obj X)
    let cy : S.obj (T.obj Y) ⟶ T.obj Y := c.α.app (T.free.obj Y)
    have h : S.map (T.map f) ≫ cy = cx ≫ T.map f := c.α.naturality (T.free.map f)
    change S.map f ≫ S.map (T.η.app Y) ≫ cy = (S.map (T.η.app X) ≫ cx) ≫ T.map f
    rw [← S.toFunctor.map_comp_assoc, T.unit_naturality, S.toFunctor.map_comp,
      Category.assoc, h, Category.assoc]

private lemma recover_action_fac {S T : CategoryTheory.Monad B} (c : Action S T.forget)
    (X : T.Algebra) : (recoverAction c).app X.A ≫ X.a = c.α.app X := by
  let a : T.free.obj X.A ⟶ X := ⟨X.a, X.assoc.symm⟩
  let cf : S.obj (T.obj X.A) ⟶ T.obj X.A := c.α.app (T.free.obj X.A)
  let cx : S.obj X.A ⟶ X.A := c.α.app X
  have h : S.map X.a ≫ cx = cf ≫ X.a := c.α.naturality a
  change (S.map (T.η.app X.A) ≫ cf) ≫ X.a = cx
  rw [Category.assoc, ← h, ← S.toFunctor.map_comp_assoc, X.unit]
  change S.toFunctor.map (𝟙 X.A) ≫ cx = cx
  simp

private lemma universal_action {F : A ⥤ B} {S T : CategoryTheory.Monad B} (a : Action T F)
    [T.toFunctor.IsRightKanExtension a.α] : Function.Bijective (restrictAction (S := S) a) := by
  constructor
  · intro c d h
    have hτ : recoverAction c = recoverAction d := by
      apply T.toFunctor.hom_ext_of_isRightKanExtension a.α
      ext X
      change (recoverAction c).app (F.obj X) ≫ a.α.app X =
        (recoverAction d).app (F.obj X) ≫ a.α.app X
      have hc := recover_action_fac c ((algebraLift a).obj X)
      have hd := recover_action_fac d ((algebraLift a).obj X)
      change (recoverAction c).app (F.obj X) ≫ a.α.app X = (restrictAction a c).α.app X at hc
      change (recoverAction d).app (F.obj X) ≫ a.α.app X = (restrictAction a d).α.app X at hd
      rw [hc, hd, h]
    apply action_ext
    ext X
    rw [← recover_action_fac c, ← recover_action_fac d, hτ]
  · intro c
    refine ⟨actionFromHom (actionHom a c), ?_⟩
    apply action_ext
    ext X
    dsimp only [restrictAction, actionFromHom, algebraLift, actionHom]
    change (T.toFunctor.liftOfIsRightKanExtension a.α S.toFunctor c.α).app (F.obj X) ≫
      a.α.app X = c.α.app X
    exact T.toFunctor.liftOfIsRightKanExtension_fac_app a.α S.toFunctor c.α X

private lemma coaction_ext {F : A ⥤ B} {T : Comonad B}
    {a b : Coaction T F} (h : a.α = b.α) : a = b := by
  cases a
  cases b
  cases h
  rfl

private def coactionFromHom {S T : Comonad B} (h : T ⟶ S) : Coaction S T.forget where
  α :=
    { app := fun X => X.a ≫ h.app X.A
      naturality := by
        intro X Y f
        change f.f ≫ Y.a ≫ h.app Y.A = (X.a ≫ h.app X.A) ≫ S.map f.f
        rw [← f.h_assoc, h.toNatTrans.naturality, Category.assoc] }
  counit X := by
    change (X.a ≫ h.app X.A) ≫ S.ε.app X.A = 𝟙 X.A
    rw [Category.assoc, h.app_ε, X.counit]
  comult X := by
    change (X.a ≫ h.app X.A) ≫ S.δ.app X.A = (X.a ≫ h.app X.A) ≫ S.map (X.a ≫ h.app X.A)
    simp only [Category.assoc, h.app_δ, X.coassoc_assoc, S.toFunctor.map_comp]
    rw [h.toNatTrans.naturality_assoc]

private def coactionHom {F : A ⥤ B} {S T : Comonad B} (a : Coaction T F)
    [T.toFunctor.IsLeftKanExtension a.α] (c : Coaction S F) : T ⟶ S := by
  let h := T.toFunctor.descOfIsLeftKanExtension a.α S.toFunctor c.α
  have ha (X : A) : a.α.app X ≫ h.app (F.obj X) = c.α.app X :=
    T.toFunctor.descOfIsLeftKanExtension_fac_app a.α S.toFunctor c.α X
  refine { toNatTrans := h, app_ε := ?_, app_δ := ?_ }
  · intro Y
    have H : h ≫ S.ε = T.ε := by
      apply T.toFunctor.hom_ext_of_isLeftKanExtension a.α
      ext X
      change a.α.app X ≫ h.app (F.obj X) ≫ S.ε.app (F.obj X) =
        a.α.app X ≫ T.ε.app (F.obj X)
      rw [← Category.assoc, ha, c.counit, a.counit]
    exact NatTrans.congr_app H Y
  · intro Y
    let rhs : T.toFunctor ⟶ S.toFunctor ⋙ S.toFunctor :=
      T.δ ≫ whiskerLeft T.toFunctor h ≫ whiskerRight h S.toFunctor
    have H : h ≫ S.δ = rhs := by
      apply T.toFunctor.hom_ext_of_isLeftKanExtension a.α
      ext X
      let x := F.obj X
      let ax : x ⟶ T.obj x := a.α.app X
      let cx : x ⟶ S.obj x := c.α.app X
      have he : ax ≫ h.app x = cx := ha X
      have hm : ax ≫ T.δ.app x = ax ≫ T.map ax := a.comult X
      have hc : cx ≫ S.δ.app x = cx ≫ S.map cx := c.comult X
      have hn : T.map ax ≫ h.app (T.obj x) ≫ S.map (h.app x) =
          h.app x ≫ S.map ax ≫ S.map (h.app x) := h.naturality_assoc ax (S.map (h.app x))
      change ax ≫ h.app x ≫ S.δ.app x =
        ax ≫ T.δ.app x ≫ h.app (T.obj x) ≫ S.map (h.app x)
      calc
        _ = cx ≫ S.map cx := by rw [← Category.assoc, he, hc]
        _ = ax ≫ h.app x ≫ S.map ax ≫ S.map (h.app x) := by
          rw [← he, S.toFunctor.map_comp, Category.assoc]
        _ = _ := by
          rw [← hn]
          simp only [← Category.assoc, hm]
    exact NatTrans.congr_app H Y

private def recoverCoaction {S T : Comonad B}
    (c : Coaction S T.forget) : T.toFunctor ⟶ S.toFunctor where
  app X := c.α.app (T.cofree.obj X) ≫ S.map (T.ε.app X)
  naturality := by
    intro X Y f
    let cx : T.obj X ⟶ S.obj (T.obj X) := c.α.app (T.cofree.obj X)
    let cy : T.obj Y ⟶ S.obj (T.obj Y) := c.α.app (T.cofree.obj Y)
    have h : T.map f ≫ cy = cx ≫ S.map (T.map f) := c.α.naturality (T.cofree.map f)
    change T.map f ≫ cy ≫ S.map (T.ε.app Y) = (cx ≫ S.map (T.ε.app X)) ≫ S.map f
    rw [← Category.assoc, h, Category.assoc, ← S.toFunctor.map_comp, T.counit_naturality,
      S.toFunctor.map_comp, Category.assoc]

private lemma recover_coaction_fac {S T : Comonad B} (c : Coaction S T.forget)
    (X : T.Coalgebra) : X.a ≫ (recoverCoaction c).app X.A = c.α.app X := by
  let a : X ⟶ T.cofree.obj X.A := ⟨X.a, X.coassoc.symm⟩
  let cf : T.obj X.A ⟶ S.obj (T.obj X.A) := c.α.app (T.cofree.obj X.A)
  let cx : X.A ⟶ S.obj X.A := c.α.app X
  have h : X.a ≫ cf = cx ≫ S.map X.a := c.α.naturality a
  change X.a ≫ cf ≫ S.map (T.ε.app X.A) = cx
  rw [← Category.assoc, h, Category.assoc, ← S.toFunctor.map_comp, X.counit,
    S.toFunctor.map_id, Category.comp_id]

private lemma universal_coaction {F : A ⥤ B} {S T : Comonad B} (a : Coaction T F)
    [T.toFunctor.IsLeftKanExtension a.α] : Function.Bijective (restrictCoaction (S := S) a) := by
  constructor
  · intro c d h
    have hτ : recoverCoaction c = recoverCoaction d := by
      apply T.toFunctor.hom_ext_of_isLeftKanExtension a.α
      ext X
      change a.α.app X ≫ (recoverCoaction c).app (F.obj X) =
        a.α.app X ≫ (recoverCoaction d).app (F.obj X)
      have hc := recover_coaction_fac c ((coalgebraLift a).obj X)
      have hd := recover_coaction_fac d ((coalgebraLift a).obj X)
      change a.α.app X ≫ (recoverCoaction c).app (F.obj X) = (restrictCoaction a c).α.app X at hc
      change a.α.app X ≫ (recoverCoaction d).app (F.obj X) = (restrictCoaction a d).α.app X at hd
      rw [hc, hd, h]
    apply coaction_ext
    ext X
    rw [← recover_coaction_fac c, ← recover_coaction_fac d, hτ]
  · intro c
    refine ⟨coactionFromHom (coactionHom a c), ?_⟩
    apply coaction_ext
    ext X
    dsimp only [restrictCoaction, coactionFromHom, coalgebraLift, coactionHom]
    change a.α.app X ≫
      (T.toFunctor.descOfIsLeftKanExtension a.α S.toFunctor c.α).app (F.obj X) = c.α.app X
    exact T.toFunctor.descOfIsLeftKanExtension_fac_app a.α S.toFunctor c.α X

private abbrev Trivial := ULift.{1} Unit

private instance : Category.{0} Trivial where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

private def trivialObj : Trivial := ⟨()⟩

private def opt : CategoryTheory.Monad (Type) := CategoryTheory.ofTypeMonad Option

private abbrev BoolFiber := Functor.Fiber opt.forget Bool

private instance fiberCategory : Category.{0} BoolFiber :=
  Functor.Fiber.fiberCategory (p := opt.forget) (S := Bool)

private def pointAlg (b : Bool) : opt.Algebra where
  A := Bool
  a := TypeCat.ofHom (fun x : Option Bool => x.getD b)
  unit := by ext x; rfl
  assoc := by
    ext x
    rcases x with _ | x
    · rfl
    · cases x <;> rfl

private def point (b : Bool) : BoolFiber := Functor.Fiber.mk (a := pointAlg b) rfl

private def chooseBool : Trivial ⥤ Type := (Functor.const Trivial).obj Bool

private def terminalMap : BoolFiber ⥤ Trivial := (Functor.const BoolFiber).obj trivialObj

private def incl : BoolFiber ⥤ opt.Algebra := Functor.Fiber.fiberInclusion

private def pointLabel (X : BoolFiber) : Bool :=
  cast X.property (X.val.a (none : Option X.val.A))

private lemma label_point (b : Bool) : pointLabel (point b) = b := rfl

private lemma label_eq {X Y : BoolFiber} (f : X ⟶ Y) : pointLabel X = pointLabel Y := by
  obtain ⟨⟨X, a, ha, ma⟩, hX⟩ := X
  obtain ⟨⟨Y, b, hb, mb⟩, hY⟩ := Y
  change X = Bool at hX
  change Y = Bool at hY
  subst X
  subst Y
  haveI := f.property
  have he := IsHomLift.fac' opt.forget (𝟙 Bool) f.val
  change f.val.f = (𝟙 Bool) ≫ (𝟙 Bool) ≫ (𝟙 Bool) at he
  have hmap : f.val.f = 𝟙 Bool := by simpa using he
  have hf := f.val.h
  have he := congrArg (fun k : Option Bool ⟶ Bool => k none) hf
  change b none = f.val.f (a none) at he
  rw [hmap] at he
  exact he.symm

private lemma not_right_adjoint : ¬ terminalMap.IsRightAdjoint := by
  intro h
  obtain ⟨L, ⟨adj⟩⟩ := h.exists_leftAdjoint
  have h₀ : L.obj trivialObj ⟶ point false := adj.counit.app (point false)
  have h₁ : L.obj trivialObj ⟶ point true := adj.counit.app (point true)
  have e := (label_eq h₀).symm.trans (label_eq h₁)
  rw [label_point, label_point] at e
  cases e

private lemma terminal_functors_eq {C : Type 1} [Category.{0} C]
    (F G : C ⥤ Trivial) : F = G := by
  refine CategoryTheory.Functor.ext (fun X => Subsingleton.elim _ _) ?_
  intro X Y f
  exact @Subsingleton.elim PUnit inferInstance _ _

private lemma incl_comp_inj {C : Type 1} [Category.{0} C] {F G : C ⥤ BoolFiber}
    (h : F ⋙ incl = G ⋙ incl) : F = G := by
  have hx (X : C) : F.obj X = G.obj X :=
    Functor.Fiber.fiberInclusion_obj_inj (Functor.congr_obj h X)
  refine CategoryTheory.Functor.ext hx ?_
  intro X Y f
  apply Functor.Fiber.hom_ext
  simpa only [Functor.comp_map, incl, Functor.map_comp, eqToHom_map] using Functor.congr_hom h f

private lemma pullback_fiber :
    IsPullback incl.toCatHom terminalMap.toCatHom opt.forget.toCatHom chooseBool.toCatHom := by
  let hcomm : incl.toCatHom ≫ opt.forget.toCatHom = terminalMap.toCatHom ≫ chooseBool.toCatHom :=
    Cat.ext (Functor.Fiber.fiberInclusion_comp_eq_const (p := opt.forget) (S := Bool))
  let hF (s : PullbackCone opt.forget.toCatHom chooseBool.toCatHom) :
      s.fst.toFunctor ⋙ opt.forget = (Functor.const s.pt).obj Bool :=
    (congrArg Cat.Hom.toFunctor s.condition).trans rfl
  letI : Category.{0} BoolFiber := fiberCategory
  let liftF (s : PullbackCone opt.forget.toCatHom chooseBool.toCatHom) :
      (s.pt : Type 1) ⥤ BoolFiber :=
    Functor.Fiber.inducedFunctor (p := opt.forget) (S := Bool) (hF s)
  let lift (s : PullbackCone opt.forget.toCatHom chooseBool.toCatHom) :
      s.pt ⟶ Cat.of BoolFiber := (liftF s).toCatHom
  refine ⟨⟨hcomm⟩, ⟨PullbackCone.IsLimit.mk hcomm lift ?_ ?_ ?_⟩⟩
  · intro s
    apply Cat.ext
    change liftF s ⋙ incl = _
    exact Functor.Fiber.inducedFunctor_comp (p := opt.forget) (S := Bool) (hF s)
  · intro s
    apply Cat.ext
    exact terminal_functors_eq _ _
  · intro s m hm _
    apply Cat.ext
    apply incl_comp_inj
    change m.toFunctor ⋙ incl = liftF s ⋙ incl
    have he : liftF s ⋙ incl = s.fst.toFunctor :=
      Functor.Fiber.inducedFunctor_comp (p := opt.forget) (S := Bool) (hF s)
    rw [he]
    exact congrArg Cat.Hom.toFunctor hm

private lemma no_monadic_right_class :
    ¬ ∃ L : MorphismProperty Cat.{0, 1}, L.rlp = MonadicClass := by
  rintro ⟨L, hL⟩
  letI : MonadicClass.IsStableUnderBaseChange := hL ▸ inferInstanceAs L.rlp.IsStableUnderBaseChange
  have hopt : MonadicClass opt.forget.toCatHom := ⟨inferInstanceAs (MonadicRightAdjoint opt.forget)⟩
  obtain ⟨hterm⟩ := MorphismProperty.IsStableUnderBaseChange.of_isPullback pullback_fiber hopt
  letI : MonadicRightAdjoint terminalMap := hterm
  exact not_right_adjoint (inferInstanceAs terminalMap.IsRightAdjoint)

end

end OMA.Codensity415860

theorem OMA.solution : type_of% @OMA.S_mo_415860.main := by
  refine ⟨OMA.Codensity415860.no_monadic_right_class, ?_, ?_⟩
  · intro A B _ _ F T a h S
    exact OMA.Codensity415860.universal_action a
  · intro A B _ _ F T a h S
    exact OMA.Codensity415860.universal_coaction a
