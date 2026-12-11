import OMAStatements.S_mo_511568

open OMA.S_mo_511568

namespace OMA.Mo511568

private theorem ntExt {C : SmallCat} {P Q : Presheaf C} {a b : NatTrans P Q}
    (h : ∀ c x, a.app c x = b.app c x) : a = b := by
  have he : a.app = b.app := funext fun c => funext (h c)
  cases a
  cases b
  cases he
  rfl

private theorem adj {C D : SmallCat} (F : CatFunctor C D)
    (X : Presheaf C) (Y : Presheaf D) :
    (∀ a, lanAdjBackward F X Y (lanAdjForward F X Y a) = a) ∧
    (∀ b, lanAdjForward F X Y (lanAdjBackward F X Y b) = b) := by
  constructor
  · intro a
    apply ntExt
    intro d p
    refine Quot.ind (β := fun q => (lanAdjBackward F X Y (lanAdjForward F X Y a)).app d q = a.app d q) (fun q => ?_) p
    rcases q with ⟨c, g, x⟩
    change Y.map g (a.app (F.obj c) (Quot.mk _ ⟨c, D.id _, x⟩)) =
      a.app d (Quot.mk _ ⟨c, g, x⟩)
    refine (a.naturality g ((lanUnit F X).app c x)).trans ?_
    exact congrArg (fun k => a.app d (Quot.mk _ ⟨c, k, x⟩)) (D.comp_id g)
  · intro b
    apply ntExt
    intro c x
    exact Y.map_id (F.obj c) (b.app c x)

private def lanEval {C D : SmallCat} (F : CatFunctor C D) (v : C.Obj) (d : D.Obj) :
    (lan F (yoneda C v)).obj d → D.Hom d (F.obj v) :=
  Quot.lift (fun p => D.comp p.2.1 (F.map p.2.2)) (by
    intro a b r
    cases r with
    | step f g x =>
      change C.Hom _ v at x
      change D.comp (D.comp g (F.map f)) (F.map x) = D.comp g (F.map (C.comp f x))
      rw [F.map_comp, D.assoc])

private theorem lanEval_bij {C D : SmallCat} (F : CatFunctor C D) (v : C.Obj) (d : D.Obj) :
    Function.Bijective (lanEval F v d) := by
  let inv : D.Hom d (F.obj v) → (lan F (yoneda C v)).obj d :=
    fun g => Quot.mk _ ⟨v, g, C.id v⟩
  apply (Function.bijective_iff_has_inverse).2
  refine ⟨inv, ?_, ?_⟩
  · intro p
    refine Quot.ind (β := fun q => inv (lanEval F v d q) = q) (fun q => ?_) p
    rcases q with ⟨c, g, f⟩
    change Quot.mk (LanRel F (yoneda C v) d) ⟨v, D.comp g (F.map f), C.id v⟩ =
      Quot.mk _ ⟨c, g, f⟩
    exact (Quot.sound (LanRel.step (F := F) (X := yoneda C v) f g (C.id v))).trans
      (congrArg (fun k : C.Hom c v => Quot.mk (LanRel F (yoneda C v) d) ⟨c, g, k⟩) (C.comp_id f))
  · intro g
    change D.comp g (F.map (C.id v)) = g
    rw [F.map_id, D.comp_id]

private theorem postBij {A B E : Type} {g : B → E} {f : A → B}
    (hg : Function.Bijective g) :
    (Function.Injective f ↔ Function.Injective (g ∘ f)) ∧
    (Function.Bijective f ↔ Function.Bijective (g ∘ f)) := by
  have hi : Function.Injective f ↔ Function.Injective (g ∘ f) :=
    ⟨fun h => hg.1.comp h, fun h _ _ e => h (congrArg g e)⟩
  exact ⟨hi, ⟨fun h => hg.comp h, fun h => ⟨hi.mpr h.1, fun b => by
    obtain ⟨a, ha⟩ := h.2 (g b)
    exact ⟨a, hg.1 ha⟩⟩⟩⟩

private theorem lanRep {C D : SmallCat} (F : CatFunctor C D) (v : C.Obj) (u : C.Obj) :
    (Function.Injective ((lanUnit F (yoneda C v)).app u) ↔
      Function.Injective (F.map (X := u) (Y := v))) ∧
    (Function.Bijective ((lanUnit F (yoneda C v)).app u) ↔
      Function.Bijective (F.map (X := u) (Y := v))) := by
  have he : lanEval F v (F.obj u) ∘ (lanUnit F (yoneda C v)).app u =
      F.map (X := u) (Y := v) := by
    funext f
    exact D.id_comp (F.map f)
  have hh := postBij (f := (lanUnit F (yoneda C v)).app u) (lanEval_bij F v (F.obj u))
  erw [he] at hh
  exact hh

private theorem lanAll {C D : SmallCat} (F : CatFunctor C D)
    (h : F.FullyFaithful) (X : Presheaf C) : (lanUnit F X).IsIso := by
  classical
  intro u
  let lift : ∀ {c : C.Obj}, D.Hom (F.obj u) (F.obj c) → C.Hom u c :=
    fun {c} g => Classical.choose ((h (X := u) (Y := c)).2 g)
  have spec : ∀ {c} (g : D.Hom (F.obj u) (F.obj c)), F.map (lift g) = g :=
    fun {_} g => Classical.choose_spec ((h (X := u)).2 g)
  let inv : (lan F X).obj (F.obj u) → X.obj u :=
    Quot.lift (fun p => X.map (lift p.2.1) p.2.2) (by
      intro a b r
      cases r with
      | step f g x =>
        change X.map (lift (D.comp g (F.map f))) x = X.map (lift g) (X.map f x)
        rw [← X.map_comp]
        congr 1
        apply h.1
        rw [spec, F.map_comp, spec])
  apply (Function.bijective_iff_has_inverse).2
  refine ⟨inv, ?_, ?_⟩
  · intro x
    change X.map (lift (D.id (F.obj u))) x = x
    have e : lift (D.id (F.obj u)) = C.id u := h.1 ((spec _).trans (F.map_id u).symm)
    rw [e, X.map_id]
  · intro p
    refine Quot.ind (β := fun q => (lanUnit F X).app u (inv q) = q) (fun q => ?_) p
    rcases q with ⟨c, g, x⟩
    change Quot.mk (LanRel F X _) ⟨u, D.id _, X.map (lift g) x⟩ =
      Quot.mk _ ⟨c, g, x⟩
    simpa only [D.id_comp, spec] using
      (Quot.sound (LanRel.step (F := F) (X := X) (lift g) (D.id _) x)).symm

private abbrev TestHom {C D : SmallCat} {F : PshFunctor C D}
    (X Y : FreeExtOb F) : Type :=
  match X, Y with
  | .inl x, .inl y => Option (C.Hom x y)
  | _, _ => Unit

private def testId {C D : SmallCat} {F : PshFunctor C D} :
    (X : FreeExtOb F) → TestHom X X
  | .inl x => some (C.id x)
  | .inr _ => ()

private def testComp {C D : SmallCat} {F : PshFunctor C D} :
    {X Y Z : FreeExtOb F} → TestHom X Y → TestHom Y Z → TestHom X Z
  | .inl _, .inl _, .inl _, f, g => f.bind fun a => g.map (C.comp a)
  | .inl _, .inr _, .inl _, _, _ => none
  | .inr _, _, _, _, _ => ()
  | .inl _, _, .inr _, _, _ => ()

private theorem testIdComp {C D : SmallCat} {F : PshFunctor C D}
    {X Y : FreeExtOb F} (f : TestHom X Y) : testComp (testId X) f = f := by
  cases X <;> cases Y <;> cases f <;> simp [testComp, testId, C.id_comp]

private theorem testCompId {C D : SmallCat} {F : PshFunctor C D}
    {X Y : FreeExtOb F} (f : TestHom X Y) : testComp f (testId Y) = f := by
  cases X <;> cases Y <;> cases f <;> simp [testComp, testId, C.comp_id]

private theorem testAssoc {C D : SmallCat} {F : PshFunctor C D}
    {W X Y Z : FreeExtOb F} (f : TestHom W X) (g : TestHom X Y) (h : TestHom Y Z) :
    testComp (testComp f g) h = testComp f (testComp g h) := by
  cases W <;> cases X <;> cases Y <;> cases Z <;>
    cases f <;> cases g <;> cases h <;> simp [testComp, C.assoc]

private def testGen {C D : SmallCat} {F : PshFunctor C D} :
    {X Y : FreeExtOb F} → FreeExtGen F X Y → TestHom X Y
  | _, _, .ofBase f => some f
  | _, _, .ofCarr _ => ()
  | _, _, .anchorK .. => ()
  | _, _, .anchorQ .. => ()

private def testPath {C D : SmallCat} {F : PshFunctor C D} :
    {X Y : FreeExtOb F} → FreeExtPath F X Y → TestHom X Y
  | _, _, .nil X => testId X
  | _, _, .cons e p => testComp (testGen e) (testPath p)

private theorem testAppend {C D : SmallCat} {F : PshFunctor C D}
    {X Y Z : FreeExtOb F} (p : FreeExtPath F X Y) (q : FreeExtPath F Y Z) :
    testPath (p.append q) = testComp (testPath p) (testPath q) := by
  induction p with
  | nil => exact (testIdComp _).symm
  | cons e p ih =>
    exact (congrArg (testComp (testGen e)) (ih q)).trans (testAssoc _ _ _).symm

private theorem testRel {C D : SmallCat} {F : PshFunctor C D}
    {X Y : FreeExtOb F} {p q : FreeExtPath F X Y} (h : FreeExtRel F p q) :
    testPath p = testPath q := by
  induction h with
  | base_id x => exact congrArg some (C.comp_id (C.id x))
  | base_comp f g =>
    exact (congrArg some (C.comp_id (C.comp f g))).trans
      (congrArg (fun k => some (C.comp f k)) (C.comp_id g)).symm
  | carr_id => rfl
  | carr_comp => rfl
  | congr_left p _ ih => rw [testAppend, testAppend, ih]
  | congr_right q _ ih => rw [testAppend, testAppend, ih]

private def testMap {C D : SmallCat} {F : PshFunctor C D} {X Y : FreeExtOb F} :
    (FreeExtCat F).Hom X Y → TestHom X Y :=
  Quot.lift testPath (fun _ _ => testRel)

private theorem testMap_comp {C D : SmallCat} {F : PshFunctor C D}
    {X Y Z : FreeExtOb F} (f : (FreeExtCat F).Hom X Y) (g : (FreeExtCat F).Hom Y Z) :
    testMap ((FreeExtCat F).comp f g) = testComp (testMap f) (testMap g) :=
  Quot.ind (β := fun f => testMap ((FreeExtCat F).comp f g) = testComp (testMap f) (testMap g))
    (fun p => Quot.ind (β := fun g => testMap ((FreeExtCat F).comp (Quot.mk _ p) g) =
      testComp (testMap (Quot.mk _ p)) (testMap g)) (fun q => testAppend p q) g) f

private theorem testMap_base {C D : SmallCat} {F : PshFunctor C D}
    {X Y : C.Obj} (f : C.Hom X Y) :
    testMap ((promote F).map f) = some f :=
  congrArg some (C.comp_id f)

private theorem promoteFaith {C D : SmallCat} (F : PshFunctor C D) : (promote F).Faithful := by
  intro X Y f g h
  have e := congrArg (testMap (F := F) (X := .inl X) (Y := .inl Y)) h
  erw [testMap_base (F := F) f, testMap_base (F := F) g] at e
  exact Option.some.inj e

private theorem reflectIso {C D : SmallCat} (F : PshFunctor C D)
    (X Y : C.Obj) (f : C.Hom X Y)
    (h : ∃ g : (FreeExtCat F).Hom (Sum.inl Y) (Sum.inl X),
      (FreeExtCat F).comp ((promote F).map f) g = (FreeExtCat F).id (Sum.inl X) ∧
      (FreeExtCat F).comp g ((promote F).map f) = (FreeExtCat F).id (Sum.inl Y)) :
    ∃ g : C.Hom Y X, C.comp f g = C.id X ∧ C.comp g f = C.id Y := by
  obtain ⟨g, h₁, h₂⟩ := h
  have e₁ := congrArg (testMap (F := F) (X := .inl X) (Y := .inl X)) h₁
  have e₂ := congrArg (testMap (F := F) (X := .inl Y) (Y := .inl Y)) h₂
  erw [testMap_comp (F := F) ((promote F).map f) g, testMap_base (F := F) f] at e₁
  erw [testMap_comp (F := F) g ((promote F).map f), testMap_base (F := F) f] at e₂
  let k : Option (C.Hom Y X) := testMap (F := F) (X := .inl Y) (Y := .inl X) g
  change (k.map (C.comp f)) = some (C.id X) at e₁
  change (k.bind fun a => some (C.comp a f)) = some (C.id Y) at e₂
  revert e₁ e₂
  generalize k = opt
  cases opt with
  | none => intro e _; nomatch e
  | some a => exact fun e₁ e₂ => ⟨a, Option.some.inj e₁, Option.some.inj e₂⟩

private def pathPsh {C D : SmallCat} (F : PshFunctor C D) : FreeExtOb F → Presheaf C
  | .inl v => yoneda C v
  | .inr A => carrPsh F A

private def pathGen {C D : SmallCat} {F : PshFunctor C D} :
    {X Y : FreeExtOb F} → FreeExtGen F X Y → NatTrans (pathPsh F X) (pathPsh F Y)
  | _, _, .ofBase f => yonedaMap C f
  | _, _, .ofCarr a => a
  | _, _, .anchorK v _ => kernelProj1 F v
  | _, _, .anchorQ v _ => imageQuot F v

private def pathAction {C D : SmallCat} {F : PshFunctor C D} :
    {X Y : FreeExtOb F} → FreeExtPath F X Y → NatTrans (pathPsh F X) (pathPsh F Y)
  | _, _, .nil X => NatTrans.id (pathPsh F X)
  | _, _, .cons e p => NatTrans.comp (pathGen e) (pathAction p)

private theorem locality {C D : SmallCat} (F : PshFunctor C D) (X Y : C.Obj) :
    Nonempty ((FreeExtCat F).Hom (Sum.inl X) (Sum.inl Y)) ↔ Nonempty (C.Hom X Y) := by
  constructor
  · rintro ⟨p⟩
    exact Quot.ind (β := fun _ => Nonempty (C.Hom X Y))
      (fun q => ⟨(pathAction (F := F) (X := .inl X) (Y := .inl Y) q).app X (C.id X)⟩) p
  · rintro ⟨f⟩
    exact ⟨(promote F).map f⟩

private theorem realLeft {C D : SmallCat} (F : PshFunctor C D) (v : C.Obj)
    (d : D.Obj) (p : (real F (yoneda C v)).obj d) :
    (realYonedaBwd F v).app d ((realYonedaFwd F v).app d p) = p := by
  refine Quot.ind (β := fun q => (realYonedaBwd F v).app d ((realYonedaFwd F v).app d q) = q)
    (fun q => ?_) p
  rcases q with ⟨c, s, f⟩
  exact (Quot.sound (RealRel.step (F := F) (P := yoneda C v) f s (C.id v))).trans
    (congrArg (fun k : C.Hom c v => Quot.mk (RealRel F (yoneda C v) d) ⟨c, s, k⟩) (C.comp_id f))

private theorem realRight {C D : SmallCat} (F : PshFunctor C D) (v : C.Obj)
    (d : D.Obj) (s : (F.obj v).obj d) :
    (realYonedaFwd F v).app d ((realYonedaBwd F v).app d s) = s :=
  congrArg (fun a : NatTrans (F.obj v) (F.obj v) => a.app d s) (F.map_id v)

private theorem realRep {C D : SmallCat} (F : PshFunctor C D) (u v : C.Obj) :
    (Function.Injective ((realUnit F (yoneda C v)).app u) ↔
      Function.Injective (F.map (X := u) (Y := v))) ∧
    (Function.Bijective ((realUnit F (yoneda C v)).app u) ↔
      Function.Bijective (F.map (X := u) (Y := v))) := by
  let ev : NatTrans (F.obj u) (real F (yoneda C v)) → NatTrans (F.obj u) (F.obj v) :=
    fun a => NatTrans.comp a (realYonedaFwd F v)
  have he : Function.Bijective ev := by
    apply Function.bijective_iff_has_inverse.mpr
    refine ⟨fun a => NatTrans.comp a (realYonedaBwd F v), ?_, ?_⟩
    · intro a
      exact ntExt (fun d s => realLeft F v d (a.app d s))
    · intro a
      exact ntExt (fun d s => realRight F v d (a.app d s))
  have ee : ev ∘ (realUnit F (yoneda C v)).app u = F.map (X := u) (Y := v) := rfl
  have hh := postBij (f := (realUnit F (yoneda C v)).app u) he
  erw [ee] at hh
  exact hh

private theorem residueEmpty {C D : SmallCat} (F : PshFunctor C D) :
    ¬ Nonempty (CarrOb F) ↔
      ∀ (u v : C.Obj), Function.Bijective (F.map (X := u) (Y := v)) := by
  classical
  constructor
  · intro h u v
    apply (realRep F u v).2.mp
    have hv : (realUnit F (yoneda C v)).IsIso := by
      by_contra hn
      exact h ⟨⟨(v, false), hn⟩⟩
    exact hv u
  · rintro h ⟨⟨⟨v, _⟩, hv⟩⟩
    exact hv (fun u => (realRep F u v).2.mpr (h u v))

private theorem yonedaBij (D : SmallCat) (u v : D.Obj) :
    Function.Bijective (yonedaMap D (u := u) (v := v)) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨fun a => a.app u (D.id u), ?_, ?_⟩
  · exact D.id_comp
  · intro a
    apply ntExt
    intro d s
    change D.Hom d u at s
    exact (a.naturality s (D.id u)).trans
      (congrArg (a.app d) (D.comp_id s))

private theorem stageZero {C D : SmallCat} (F : CatFunctor C D) :
    ¬ Nonempty (CarrOb (towerFunc F 0)) ↔ F.FullyFaithful := by
  rw [residueEmpty]
  constructor
  · intro h u v
    exact (postBij (f := F.map) (yonedaBij D (F.obj u) (F.obj v))).2.mpr (h u v)
  · intro h u v
    exact (postBij (f := F.map) (yonedaBij D (F.obj u) (F.obj v))).2.mp h

private theorem extendNonfaith {C D : SmallCat} (F : PshFunctor C D) (h : ¬ F.Faithful) :
    ¬ (extendFunctor F).Faithful := by
  intro hi
  apply h
  intro u v _f _g hfg
  apply promoteFaith F (X := u) (Y := v)
  exact hi (show (extendFunctor F).map ((promote F).map _f) =
    (extendFunctor F).map ((promote F).map _g) from hfg)

private def imageToKernel {C D : SmallCat} (F : PshFunctor C D) (h : F.Faithful)
    (v : C.Obj) : NatTrans (ImagePsh F v) (KernelPair F v) where
  app := fun u => Quot.lift (fun f => ⟨(f, f), rfl⟩) (fun _f _g e =>
    congrArg (fun k : C.Hom u v => (⟨(k, k), rfl⟩ : (KernelPair F v).obj u))
      ((realRep F u v).1.mpr (@h u v) e))
  naturality := fun _ => Quot.ind (fun _ => rfl)

private theorem residueNonfaith {C D : SmallCat} (F : PshFunctor C D)
    (hr : Nonempty (CarrOb F)) : ¬ (extendFunctor F).Faithful := by
  classical
  by_cases h : F.Faithful
  · obtain ⟨⟨⟨v, _⟩, hv⟩⟩ := hr
    let a : (CarrCat F).Hom ⟨(v, true), hv⟩ ⟨(v, false), hv⟩ :=
      imageToKernel F (fun {x y} => @h x y) v
    let p : FreeExtPath F (.inl v) (.inl v) :=
      .cons (.anchorQ v hv) (.cons (.ofCarr a) (.cons (.anchorK v hv) (.nil _)))
    intro hi
    have e : (extendFunctor F).map (Quot.mk _ p) =
        (extendFunctor F).map ((FreeExtCat F).id (.inl v)) := by
      apply ntExt
      intro d s
      exact realRight F v d s
    have ep := hi e
    have en := congrArg (testMap (F := F) (X := .inl v) (Y := .inl v)) ep
    change (none : Option (C.Hom v v)) = some (C.id v) at en
    cases en
  · exact extendNonfaith F h

private theorem towerResult {C D : SmallCat} (F : CatFunctor C D) (h : ¬ F.FullyFaithful) :
    ¬ (towerFunc F 1).Faithful ∧ ∀ n : Nat, Nonempty (CarrOb (towerFunc F n)) := by
  classical
  have h₀ : Nonempty (CarrOb (towerFunc F 0)) := by
    by_contra ha
    exact h ((stageZero F).mp ha)
  have h₁ : ¬ (towerFunc F 1).Faithful := residueNonfaith _ h₀
  refine ⟨h₁, ?_⟩
  have hn : ∀ n : Nat, ¬ (towerFunc F (n + 1)).Faithful := by
    intro n
    induction n with
    | zero => exact h₁
    | succ n ih => exact extendNonfaith _ ih
  intro n
  cases n with
  | zero => exact h₀
  | succ n =>
    by_contra ha
    exact hn n (fun {u v} => ((residueEmpty _).mp ha u v).1)

private theorem bicyclicExample :
    bicyclicIncl.Faithful ∧ ¬ (lanUnit bicyclicIncl bicyclicTorsionPsh).IsMonic := by
  constructor
  · intro X Y f g h
    exact (Nat.zero_add f).symm.trans ((congrFun h 0).trans (Nat.zero_add g))
  · intro h
    let r := LanRel bicyclicIncl bicyclicTorsionPsh ()
    have step (x : Fin 3) : Quot.mk r ⟨(), fun n => n, x⟩ =
        Quot.mk r ⟨(), Nat.pred, (2 : Fin 3)⟩ := by
      have e : EndNatCat.comp (X := ()) Nat.pred (bicyclicIncl.map (X := ()) (Y := ()) (1 : Nat)) =
          fun n => n := by
        funext n
        rfl
      exact (congrArg (fun g : Nat → Nat => Quot.mk r ⟨(), g, x⟩) e.symm).trans
        (Quot.sound (LanRel.step (F := bicyclicIncl) (X := bicyclicTorsionPsh)
          (c' := ()) (c := ()) (d := ()) (1 : Nat) Nat.pred x))
    have he : (0 : Fin 3) = 1 := h () ((step 0).trans (step 1).symm)
    exact (by decide : (0 : Fin 3) ≠ 1) he

private theorem crownStep {x y : CrownObj} (f : CrownHom x y) (b : Bool) :
    Quot.mk (LanRel crownToTerm crownMobiusPsh ()) ⟨y, (), b⟩ =
    Quot.mk (LanRel crownToTerm crownMobiusPsh ()) ⟨x, (), crownMobiusPsh.map f b⟩ :=
  Quot.sound (LanRel.step (F := crownToTerm) (X := crownMobiusPsh) (d := ()) f () b)

private theorem crownBij {x y : CrownCat.Obj} (f : CrownCat.Hom x y) :
    Function.Bijective (crownMobiusPsh.map f) := by
  change CrownHom x y at f
  cases f <;> try exact Function.bijective_id
  apply Function.bijective_iff_has_inverse.mpr
  exact ⟨Bool.not, fun b => by cases b <;> rfl, fun b => by cases b <;> rfl⟩

private theorem crownExample :
    crownToTerm.Faithful ∧ crownMobiusPsh.IsTorsionFree ∧
    (∀ {x y : CrownCat.Obj} (f : CrownCat.Hom x y),
      Function.Bijective (crownMobiusPsh.map f)) ∧
    ¬ (lanUnit crownToTerm crownMobiusPsh).IsMonic := by
  refine ⟨?_, fun {_ _} f => (crownBij f).1, @crownBij, ?_⟩
  · intro x y f g _
    change CrownHom x y at f g
    cases f <;> cases g <;> rfl
  · intro h
    have e₁ := crownStep CrownHom.f0 false
    have e₂ := crownStep CrownHom.g0 false
    have e₃ := crownStep CrownHom.g1 false
    have e₄ := crownStep CrownHom.f1 true
    have e : false = true := h CrownObj.a0 (e₁.trans (e₂.symm.trans (e₃.trans e₄.symm)))
    cases e

end OMA.Mo511568

open OMA.Mo511568 in
theorem OMA.solution : type_of% @OMA.S_mo_511568.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C D F
    refine ⟨adj F, fun v => ⟨?_, ?_⟩⟩
    · exact ⟨fun h u => (lanRep F v u).1.mp (h u),
        fun h u => (lanRep F v u).1.mpr (h u)⟩
    · exact ⟨fun h u => (lanRep F v u).2.mp (h u),
        fun h u => (lanRep F v u).2.mpr (h u)⟩
  · intro C D F
    exact ⟨fun {u v} => @promoteFaith C D F u v, reflectIso F, locality F,
      fun _ => rfl, fun {_ _} _ => rfl⟩
  · intro C D F
    refine ⟨stageZero F, towerResult F, ?_⟩
    constructor
    · rintro ⟨n, hn⟩
      classical
      by_contra hf
      exact hn ((towerResult F hf).2 n)
    · intro h
      exact ⟨0, (stageZero F).mpr h⟩
  · refine ⟨?_, bicyclicExample, crownExample⟩
    intro C D F
    exact ⟨lanAll F, fun h {u v} => (lanRep F v u).1.mp (h (yoneda C v) u)⟩
