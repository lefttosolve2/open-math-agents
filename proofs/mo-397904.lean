import OMAStatements.S_mo_397904

namespace OMA.P_mo_397904

open OMA.S_mo_397904

universe u

/-! ## Section 1: Extensionality and Hom-Transport Helpers -/

private theorem catFunctor_ext {A B : SmallCat.{u}} {F G : CatFunctor A B}
    (ho : F.obj = G.obj)
    (hm : ∀ (x y : A.Obj) (f : A.Hom x y),
      ho ▸ F.map f = G.map f) : F = G := by
  cases F with
  | mk Fo Fm Fmi Fmc =>
    cases G with
    | mk Go Gm Gmi Gmc =>
      dsimp only at ho
      subst ho
      have hmap : @Fm = @Gm := by
        funext x y f
        exact hm x y f
      subst hmap
      rfl

private theorem pshHom_ext {C : SmallCat.{u}} {X Y : PSh.{u} C} {α β : PShHom X Y}
    (h : ∀ (a : C.Obj) (x : X.obj a), α.app a x = β.app a x) : α = β := by
  cases α with
  | mk αa αn =>
    cases β with
    | mk βa βn =>
      have happ : αa = βa := by
        funext a x
        exact h a x
      subst happ
      rfl

private def homCast {C : SmallCat.{u}} (E : PEnrichedCat.{u} C)
    {x₁ x₂ y₁ y₂ : E.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂) (a : C.Obj)
    (f : (E.Hom x₁ y₁).obj a) : (E.Hom x₂ y₂).obj a :=
  hx ▸ hy ▸ f

private theorem homCast_rfl {C : SmallCat.{u}} (E : PEnrichedCat.{u} C)
    {x y : E.Obj} (a : C.Obj) (f : (E.Hom x y).obj a) :
    homCast E rfl rfl a f = f := rfl

private theorem homCast_trans {C : SmallCat.{u}} (E : PEnrichedCat.{u} C)
    {x₁ x₂ x₃ y₁ y₂ y₃ : E.Obj}
    (hx₁ : x₁ = x₂) (hx₂ : x₂ = x₃) (hy₁ : y₁ = y₂) (hy₂ : y₂ = y₃)
    (a : C.Obj) (f : (E.Hom x₁ y₁).obj a) :
    homCast E hx₂ hy₂ a (homCast E hx₁ hy₁ a f) =
      homCast E (hx₁.trans hx₂) (hy₁.trans hy₂) a f := by
  cases hx₁; cases hx₂; cases hy₁; cases hy₂; rfl

private theorem homCast_map {C : SmallCat.{u}} (E : PEnrichedCat.{u} C)
    {x₁ x₂ y₁ y₂ : E.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {a b : C.Obj} (k : C.Hom b a) (f : (E.Hom x₁ y₁).obj a) :
    (E.Hom x₂ y₂).map k (homCast E hx hy a f) =
      homCast E hx hy b ((E.Hom x₁ y₁).map k f) := by
  cases hx; cases hy; rfl

private theorem homCast_comp {C : SmallCat.{u}} (E : PEnrichedCat.{u} C)
    {x₁ x₂ y₁ y₂ z₁ z₂ : E.Obj}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂)
    (a : C.Obj) (g : (E.Hom y₁ z₁).obj a) (f : (E.Hom x₁ y₁).obj a) :
    E.comp a (homCast E hy hz a g) (homCast E hx hy a f) =
      homCast E hx hz a (E.comp a g f) := by
  cases hx; cases hy; cases hz; rfl

private theorem homCast_id {C : SmallCat.{u}} (E : PEnrichedCat.{u} C)
    {x₁ x₂ : E.Obj} (hx : x₁ = x₂) (a : C.Obj) :
    homCast E hx hx a (E.id x₁ a) = E.id x₂ a := by
  cases hx; rfl

private theorem homCast_functor {C : SmallCat.{u}} {E₁ E₂ : PEnrichedCat.{u} C}
    (G : PEnrichedFunctor E₁ E₂) {x₁ x₂ y₁ y₂ : E₁.Obj}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (a : C.Obj) (f : (E₁.Hom x₁ y₁).obj a) :
    G.map.app a (homCast E₁ hx hy a f) =
      homCast E₂ (congrArg G.obj hx) (congrArg G.obj hy) a (G.map.app a f) := by
  cases hx; cases hy; rfl

private theorem pEnrichedFunctor_ext {C : SmallCat.{u}} {E₁ E₂ : PEnrichedCat.{u} C}
    {F G : PEnrichedFunctor E₁ E₂}
    (ho : F.obj = G.obj)
    (hm : ∀ (x y : E₁.Obj) (a : C.Obj) (f : (E₁.Hom x y).obj a),
      homCast E₂ (congrFun ho x) (congrFun ho y) a (F.map.app a f) = G.map.app a f) :
    F = G := by
  cases F with
  | mk Fo Fm Fmi Fmc =>
    cases G with
    | mk Go Gm Gmi Gmc =>
      dsimp only at ho
      subst ho
      have hmap : @Fm = @Gm := by
        funext x y
        apply pshHom_ext
        intro a f
        exact hm x y a f
      subst hmap
      rfl

/-! ## Section 2: Diagonal Generalized Nerve `N' : Cat_P → PSh(C)` -/

private abbrev evalCat {C : SmallCat.{u}} (E : PEnrichedCat.{u} C) (a : C.Obj) : SmallCat.{u} where
  Obj := E.Obj
  Hom x y := (E.Hom x y).obj a
  id x := E.id x a
  comp g f := E.comp a g f
  id_comp f := E.id_comp a f
  comp_id f := E.comp_id a f
  comp_assoc h g f := E.comp_assoc a h g f

private def evalCatRestrict {C : SmallCat.{u}} (E : PEnrichedCat.{u} C)
    {a b : C.Obj} (f : C.Hom b a) : CatFunctor (evalCat E a) (evalCat E b) where
  obj x := x
  map g := (E.Hom _ _).map f g
  map_id x := E.id_nat x f
  map_comp g h := E.comp_nat f g h

private def evalCatMap {C : SmallCat.{u}} {E₁ E₂ : PEnrichedCat.{u} C}
    (G : PEnrichedFunctor E₁ E₂) (a : C.Obj) : CatFunctor (evalCat E₁ a) (evalCat E₂ a) where
  obj := G.obj
  map g := G.map.app a g
  map_id x := G.map_id x a
  map_comp g f := G.map_comp a g f

private abbrev diagNerveObj {C : SmallCat.{u}} (p : CatDiagram.{u} C)
    (E : PEnrichedCat.{u} C) : PSh.{u} C where
  obj a := CatFunctor (p.obj a) (evalCat E a)
  map f F := CatFunctor.comp (evalCatRestrict E f) (CatFunctor.comp F (p.map f))
  map_id a F := by
    rw [p.map_id]
    apply catFunctor_ext (F := CatFunctor.comp (evalCatRestrict E (C.id a))
      (CatFunctor.comp F { obj := fun z => z, map := fun m => m, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }))
      (G := F) rfl
    intro x y g
    exact (E.Hom (F.obj x) (F.obj y)).map_id a (F.map g)
  map_comp g f F := by
    rw [p.map_comp]
    apply catFunctor_ext
      (F := CatFunctor.comp (evalCatRestrict E (C.comp g f)) (CatFunctor.comp F (CatFunctor.comp (p.map g) (p.map f))))
      (G := CatFunctor.comp (evalCatRestrict E f) (CatFunctor.comp (CatFunctor.comp (evalCatRestrict E g) (CatFunctor.comp F (p.map g))) (p.map f))) rfl
    intro x y m
    exact (E.Hom _ _).map_comp g f (F.map ((p.map g).map ((p.map f).map m)))

private def diagNerveMap {C : SmallCat.{u}} (p : CatDiagram.{u} C)
    {E₁ E₂ : PEnrichedCat.{u} C} (G : PEnrichedFunctor E₁ E₂) :
    PShHom (diagNerveObj p E₁) (diagNerveObj p E₂) where
  app a F := CatFunctor.comp (evalCatMap G a) F
  naturality f F := by
    apply catFunctor_ext (F := CatFunctor.comp (evalCatMap G _) ((diagNerveObj p E₁).map f F))
      (G := (diagNerveObj p E₂).map f (CatFunctor.comp (evalCatMap G _) F)) rfl
    intro x y g
    exact G.map.naturality f (F.map ((p.map f).map g))

private theorem diagNerveMap_id {C : SmallCat.{u}} (p : CatDiagram.{u} C)
    (E : PEnrichedCat.{u} C) :
    diagNerveMap p (PEnrichedFunctor.id E) = PShHom.id (diagNerveObj p E) := by
  apply pshHom_ext
  intro a F
  apply catFunctor_ext rfl
  intro _ _ _
  rfl

private theorem diagNerveMap_comp {C : SmallCat.{u}} (p : CatDiagram.{u} C)
    {E₁ E₂ E₃ : PEnrichedCat.{u} C}
    (G : PEnrichedFunctor E₂ E₃) (F : PEnrichedFunctor E₁ E₂) :
    diagNerveMap p (PEnrichedFunctor.comp G F) =
      PShHom.comp (diagNerveMap p G) (diagNerveMap p F) := by
  apply pshHom_ext
  intro a H
  apply catFunctor_ext rfl
  intro _ _ _
  rfl

private def diagIsoTo {C : SmallCat.{u}} (p : CatDiagram.{u} C) (D : SmallCat.{u}) :
    PShHom (diagNerveObj p (constEnrich C D)) (genNerve p D) where
  app _ F := F
  naturality _ _ := rfl

private def diagIsoInv {C : SmallCat.{u}} (p : CatDiagram.{u} C) (D : SmallCat.{u}) :
    PShHom (genNerve p D) (diagNerveObj p (constEnrich C D)) where
  app _ F := F
  naturality _ _ := rfl

/-! ## Section 3: Explicit Left Adjoint `Cfrak : PSh(C) → Cat_P` -/

private structure ObjRaw {C : SmallCat.{u}} (p : CatDiagram.{u} C) (X : PSh.{u} C) where
  idx : C.Obj
  elem : X.obj idx
  pt : (p.obj idx).Obj

private inductive ObjRel {C : SmallCat.{u}} (p : CatDiagram.{u} C) (X : PSh.{u} C) :
    ObjRaw p X → ObjRaw p X → Prop where
  | step {a b : C.Obj} (f : C.Hom b a) (x : X.obj a) (u : (p.obj b).Obj) :
      ObjRel p X ⟨b, X.map f x, u⟩ ⟨a, x, (p.map f).obj u⟩

private def ObjQuot {C : SmallCat.{u}} (p : CatDiagram.{u} C) (X : PSh.{u} C) : Type u :=
  Quot (ObjRel p X)

private abbrev objMk {C : SmallCat.{u}} (p : CatDiagram.{u} C) (X : PSh.{u} C)
    (a : C.Obj) (x : X.obj a) (u : (p.obj a).Obj) : ObjQuot p X :=
  Quot.mk (ObjRel p X) ⟨a, x, u⟩

private theorem objMk_nat {C : SmallCat.{u}} (p : CatDiagram.{u} C) (X : PSh.{u} C)
    {a b : C.Obj} (f : C.Hom b a) (x : X.obj a) (u : (p.obj b).Obj) :
    objMk p X b (X.map f x) u = objMk p X a x ((p.map f).obj u) :=
  Quot.sound (ObjRel.step f x u)

private def objMap {C : SmallCat.{u}} (p : CatDiagram.{u} C) {X Y : PSh.{u} C}
    (α : PShHom X Y) : ObjQuot p X → ObjQuot p Y :=
  Quot.lift
    (fun r => objMk p Y r.idx (α.app r.idx r.elem) r.pt)
    (fun _ _ h => by
      cases h with
      | step f x u =>
        dsimp only
        rw [α.naturality f x]
        exact objMk_nat p Y f (α.app _ x) u)

private theorem objMap_id {C : SmallCat.{u}} (p : CatDiagram.{u} C) (X : PSh.{u} C) :
    objMap p (PShHom.id X) = fun U => U := by
  funext U
  induction U using Quot.ind with
  | _ r => rfl

private theorem objMap_comp {C : SmallCat.{u}} (p : CatDiagram.{u} C) {X Y Z : PSh.{u} C}
    (β : PShHom Y Z) (α : PShHom X Y) :
    objMap p (PShHom.comp β α) = fun U => objMap p β (objMap p α U) := by
  funext U
  induction U using Quot.ind with
  | _ r => rfl

/-- Formal composable paths of generators at stage `b ∈ C`. -/
private inductive CPath {C : SmallCat.{u}} (p : CatDiagram.{u} C) (X : PSh.{u} C) (b : C.Obj) :
    ObjQuot p X → ObjQuot p X → Type u where
  | nil (U : ObjQuot p X) : CPath p X b U U
  | cons {U V W : ObjQuot p X}
      (a : C.Obj) (h : C.Hom b a) (x : X.obj a)
      (u v : (p.obj a).Obj) (g : (p.obj a).Hom u v)
      (hu : objMk p X a x u = U) (hv : objMk p X a x v = V)
      (rest : CPath p X b V W) : CPath p X b U W

private def pathAppend {C : SmallCat.{u}} {p : CatDiagram.{u} C} {X : PSh.{u} C} {b : C.Obj}
    {U V W : ObjQuot p X} : CPath p X b U V → CPath p X b V W → CPath p X b U W
  | .nil _, q₂ => q₂
  | .cons a h x u v g hu hv rest, q₂ =>
      .cons a h x u v g hu hv (pathAppend rest q₂)

private theorem pathAppend_nil {C : SmallCat.{u}} {p : CatDiagram.{u} C} {X : PSh.{u} C}
    {b : C.Obj} {U V : ObjQuot p X} (q : CPath p X b U V) :
    pathAppend q (.nil V) = q := by
  induction q with
  | nil _ => rfl
  | cons a h x u v g hu hv rest ih =>
    dsimp only [pathAppend]
    rw [ih]

private theorem pathAppend_assoc {C : SmallCat.{u}} {p : CatDiagram.{u} C} {X : PSh.{u} C}
    {b : C.Obj} {U V W Z : ObjQuot p X}
    (q₁ : CPath p X b U V) (q₂ : CPath p X b V W) (q₃ : CPath p X b W Z) :
    pathAppend (pathAppend q₁ q₂) q₃ = pathAppend q₁ (pathAppend q₂ q₃) := by
  induction q₁ with
  | nil _ => rfl
  | cons a h x u v g hu hv rest ih =>
    dsimp only [pathAppend]
    rw [ih]

private def pathRestrict {C : SmallCat.{u}} {p : CatDiagram.{u} C} {X : PSh.{u} C}
    {b b' : C.Obj} (f : C.Hom b' b) {U V : ObjQuot p X} :
    CPath p X b U V → CPath p X b' U V
  | .nil U => .nil U
  | .cons a h x u v g hu hv rest =>
      .cons a (C.comp h f) x u v g hu hv (pathRestrict f rest)

private theorem pathRestrict_id {C : SmallCat.{u}} {p : CatDiagram.{u} C} {X : PSh.{u} C}
    {b : C.Obj} {U V : ObjQuot p X} (q : CPath p X b U V) :
    pathRestrict (C.id b) q = q := by
  induction q with
  | nil _ => rfl
  | cons a h x u v g hu hv rest ih =>
    dsimp only [pathRestrict]
    rw [C.comp_id, ih]

private theorem pathRestrict_comp {C : SmallCat.{u}} {p : CatDiagram.{u} C} {X : PSh.{u} C}
    {b₁ b₂ b₃ : C.Obj} (g : C.Hom b₂ b₁) (f : C.Hom b₃ b₂) {U V : ObjQuot p X}
    (q : CPath p X b₁ U V) :
    pathRestrict (C.comp g f) q = pathRestrict f (pathRestrict g q) := by
  induction q with
  | nil _ => rfl
  | cons a h x u v m hu hv rest ih =>
    dsimp only [pathRestrict]
    rw [C.comp_assoc, ih]

private theorem pathRestrict_append {C : SmallCat.{u}} {p : CatDiagram.{u} C} {X : PSh.{u} C}
    {b b' : C.Obj} (f : C.Hom b' b) {U V W : ObjQuot p X}
    (q₁ : CPath p X b U V) (q₂ : CPath p X b V W) :
    pathRestrict f (pathAppend q₁ q₂) = pathAppend (pathRestrict f q₁) (pathRestrict f q₂) := by
  induction q₁ with
  | nil _ => rfl
  | cons a h x u v g hu hv rest ih =>
    dsimp only [pathAppend, pathRestrict]
    rw [ih]

private def pathMap {C : SmallCat.{u}} {p : CatDiagram.{u} C} {X Y : PSh.{u} C}
    (α : PShHom X Y) {b : C.Obj} {U V : ObjQuot p X} :
    CPath p X b U V → CPath p Y b (objMap p α U) (objMap p α V)
  | .nil U => .nil (objMap p α U)
  | .cons a h x u v g hu hv rest =>
      .cons a h (α.app a x) u v g
        (congrArg (objMap p α) hu) (congrArg (objMap p α) hv)
        (pathMap α rest)

private theorem pathMap_append {C : SmallCat.{u}} {p : CatDiagram.{u} C} {X Y : PSh.{u} C}
    (α : PShHom X Y) {b : C.Obj} {U V W : ObjQuot p X}
    (q₁ : CPath p X b U V) (q₂ : CPath p X b V W) :
    pathMap α (pathAppend q₁ q₂) = pathAppend (pathMap α q₁) (pathMap α q₂) := by
  induction q₁ with
  | nil _ => rfl
  | cons a h x u v g hu hv rest ih =>
    dsimp only [pathAppend, pathMap]
    rw [ih]

private theorem pathMap_restrict {C : SmallCat.{u}} {p : CatDiagram.{u} C} {X Y : PSh.{u} C}
    (α : PShHom X Y) {b b' : C.Obj} (f : C.Hom b' b) {U V : ObjQuot p X}
    (q : CPath p X b U V) :
    pathMap α (pathRestrict f q) = pathRestrict f (pathMap α q) := by
  induction q with
  | nil _ => rfl
  | cons a h x u v g hu hv rest ih =>
    dsimp only [pathRestrict, pathMap]
    rw [ih]

/-- Congruence relation on formal paths at stage `b ∈ C`. -/
private inductive PathRel {C : SmallCat.{u}} (p : CatDiagram.{u} C) (X : PSh.{u} C) (b : C.Obj) :
    {U V : ObjQuot p X} → CPath p X b U V → CPath p X b U V → Prop where
  | refl {U V : ObjQuot p X} (q : CPath p X b U V) : PathRel p X b q q
  | symm {U V : ObjQuot p X} {q₁ q₂ : CPath p X b U V} :
      PathRel p X b q₁ q₂ → PathRel p X b q₂ q₁
  | trans {U V : ObjQuot p X} {q₁ q₂ q₃ : CPath p X b U V} :
      PathRel p X b q₁ q₂ → PathRel p X b q₂ q₃ → PathRel p X b q₁ q₃
  | append_cong {U V W : ObjQuot p X} {q₁ q₁' : CPath p X b U V} {q₂ q₂' : CPath p X b V W} :
      PathRel p X b q₁ q₁' → PathRel p X b q₂ q₂' →
      PathRel p X b (pathAppend q₁ q₂) (pathAppend q₁' q₂')
  | id_rel {U : ObjQuot p X} (a : C.Obj) (h : C.Hom b a) (x : X.obj a)
      (u : (p.obj a).Obj) (hu : objMk p X a x u = U) :
      PathRel p X b (.cons a h x u u ((p.obj a).id u) hu hu (.nil U)) (.nil U)
  | comp_rel {U V W : ObjQuot p X} (a : C.Obj) (h : C.Hom b a) (x : X.obj a)
      (u v w : (p.obj a).Obj) (g₁ : (p.obj a).Hom u v) (g₂ : (p.obj a).Hom v w)
      (hu : objMk p X a x u = U) (hv : objMk p X a x v = V) (hw : objMk p X a x w = W) :
      PathRel p X b
        (.cons a h x u v g₁ hu hv (.cons a h x v w g₂ hv hw (.nil W)))
        (.cons a h x u w ((p.obj a).comp g₂ g₁) hu hw (.nil W))
  | nat_rel {U V : ObjQuot p X} {a' a : C.Obj} (f : C.Hom a' a) (h' : C.Hom b a')
      (x : X.obj a) (u' v' : (p.obj a').Obj) (g' : (p.obj a').Hom u' v')
      (hu' : objMk p X a' (X.map f x) u' = U) (hv' : objMk p X a' (X.map f x) v' = V) :
      PathRel p X b
        (.cons a' h' (X.map f x) u' v' g' hu' hv' (.nil V))
        (.cons a (C.comp f h') x ((p.map f).obj u') ((p.map f).obj v') ((p.map f).map g')
          ((objMk_nat p X f x u').symm.trans hu')
          ((objMk_nat p X f x v').symm.trans hv') (.nil V))

private theorem pathRestrict_resp {C : SmallCat.{u}} {p : CatDiagram.{u} C} {X : PSh.{u} C}
    {b b' : C.Obj} (f : C.Hom b' b) {U V : ObjQuot p X}
    {q₁ q₂ : CPath p X b U V} (hr : PathRel p X b q₁ q₂) :
    PathRel p X b' (pathRestrict f q₁) (pathRestrict f q₂) := by
  induction hr with
  | refl q => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | append_cong _ _ ih₁ ih₂ =>
    rw [pathRestrict_append, pathRestrict_append]
    exact .append_cong ih₁ ih₂
  | id_rel a h x u hu => exact .id_rel a (C.comp h f) x u hu
  | comp_rel a h x u v w g₁ g₂ hu hv hw =>
    exact .comp_rel a (C.comp h f) x u v w g₁ g₂ hu hv hw
  | nat_rel f₀ h' x u' v' g' hu' hv' =>
    dsimp only [pathRestrict]
    rw [C.comp_assoc]
    exact .nat_rel f₀ (C.comp h' f) x u' v' g' hu' hv'

private theorem pathMap_resp {C : SmallCat.{u}} {p : CatDiagram.{u} C} {X Y : PSh.{u} C}
    (α : PShHom X Y) {b : C.Obj} {U V : ObjQuot p X}
    {q₁ q₂ : CPath p X b U V} (hr : PathRel p X b q₁ q₂) :
    PathRel p Y b (pathMap α q₁) (pathMap α q₂) := by
  induction hr with
  | refl q => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | append_cong _ _ ih₁ ih₂ =>
    rw [pathMap_append, pathMap_append]
    exact .append_cong ih₁ ih₂
  | id_rel a h x u hu =>
    exact .id_rel a h (α.app a x) u (congrArg (objMap p α) hu)
  | comp_rel a h x u v w g₁ g₂ hu hv hw =>
    exact .comp_rel a h (α.app a x) u v w g₁ g₂
      (congrArg (objMap p α) hu) (congrArg (objMap p α) hv) (congrArg (objMap p α) hw)
  | nat_rel f h' x u' v' g' hu' hv' =>
    dsimp only [pathMap]
    have hnat := α.naturality f x
    have hgen : ∀ (y' : Y.obj _) (hy : y' = Y.map f (α.app _ x))
        (hu : objMk p Y _ y' u' = objMap p α _) (hv : objMk p Y _ y' v' = objMap p α _),
        PathRel p Y b
          (.cons _ h' y' u' v' g' hu hv (.nil _))
          (.cons _ (C.comp f h') (α.app _ x) ((p.map f).obj u') ((p.map f).obj v') ((p.map f).map g')
            (congrArg (objMap p α) ((objMk_nat p X f x u').symm.trans hu'))
            (congrArg (objMap p α) ((objMk_nat p X f x v').symm.trans hv')) (.nil _)) := by
      intro y' hy hu hv
      subst hy
      exact .nat_rel f h' (α.app _ x) u' v' g' hu hv
    exact hgen (α.app _ (X.map f x)) hnat (congrArg (objMap p α) hu') (congrArg (objMap p α) hv')

private abbrev cfrakHom {C : SmallCat.{u}} (p : CatDiagram.{u} C) (X : PSh.{u} C)
    (U V : ObjQuot p X) : PSh.{u} C where
  obj b := Quot (PathRel p X b (U := U) (V := V))
  map f := Quot.lift (fun q => Quot.mk _ (pathRestrict f q))
    (fun _ _ h => Quot.sound (pathRestrict_resp f h))
  map_id b q := by
    induction q using Quot.ind with
    | _ r => exact congrArg (Quot.mk _) (pathRestrict_id r)
  map_comp g f q := by
    induction q using Quot.ind with
    | _ r => exact congrArg (Quot.mk _) (pathRestrict_comp g f r)

private abbrev cfrakObj {C : SmallCat.{u}} (p : CatDiagram.{u} C) (X : PSh.{u} C) :
    PEnrichedCat.{u} C where
  Obj := ObjQuot p X
  Hom := cfrakHom p X
  id U _ := Quot.mk _ (.nil U)
  id_nat := fun _ {_ _} _ => rfl
  comp {_ _ _} _ q₂ q₁ :=
    Quot.lift
      (fun r₂ => Quot.lift (fun r₁ => Quot.mk _ (pathAppend r₁ r₂))
        (fun _ _ h₁ => Quot.sound (PathRel.append_cong h₁ (PathRel.refl r₂))) q₁)
      (fun _ _ h₂ => by
        induction q₁ using Quot.ind with
        | _ r₁ => exact Quot.sound (PathRel.append_cong (PathRel.refl r₁) h₂))
      q₂
  comp_nat f q₂ q₁ := by
    induction q₂ using Quot.ind with
    | _ r₂ =>
      induction q₁ using Quot.ind with
      | _ r₁ => exact congrArg (Quot.mk _) (pathRestrict_append f r₁ r₂)
  id_comp _ q := by
    induction q using Quot.ind with
    | _ r => exact congrArg (Quot.mk _) (pathAppend_nil r)
  comp_id _ q := by
    induction q using Quot.ind with
    | _ r => rfl
  comp_assoc _ q₃ q₂ q₁ := by
    induction q₃ using Quot.ind with
    | _ r₃ =>
      induction q₂ using Quot.ind with
      | _ r₂ =>
        induction q₁ using Quot.ind with
        | _ r₁ => exact congrArg (Quot.mk _) (pathAppend_assoc r₁ r₂ r₃).symm

private def cfrakMap {C : SmallCat.{u}} (p : CatDiagram.{u} C) {X Y : PSh.{u} C}
    (α : PShHom X Y) : PEnrichedFunctor (cfrakObj p X) (cfrakObj p Y) where
  obj := objMap p α
  map :=
    { app := fun _ => Quot.lift (fun q => Quot.mk _ (pathMap α q))
        (fun _ _ h => Quot.sound (pathMap_resp α h))
      naturality := fun f q => by
        induction q using Quot.ind with
        | _ r => exact congrArg (Quot.mk _) (pathMap_restrict α f r) }
  map_id _ _ := rfl
  map_comp _ q₂ q₁ := by
    induction q₂ using Quot.ind with
    | _ r₂ =>
      induction q₁ using Quot.ind with
      | _ r₁ => exact congrArg (Quot.mk _) (pathMap_append α r₁ r₂)

private theorem cfrakMap_id {C : SmallCat.{u}} (p : CatDiagram.{u} C) (X : PSh.{u} C) :
    cfrakMap p (PShHom.id X) = PEnrichedFunctor.id (cfrakObj p X) := by
  have ho : objMap p (PShHom.id X) = fun U => U := objMap_id p X
  apply pEnrichedFunctor_ext ho
  intro U V b q
  induction q using Quot.ind with
  | _ r =>
    have hgen : ∀ {A B : ObjQuot p X} (s : CPath p X b A B),
        homCast (cfrakObj p X) (congrFun ho A) (congrFun ho B) b
          (Quot.mk _ (pathMap (PShHom.id X) s)) = Quot.mk _ s := by
      intro A B s
      induction s with
      | nil W =>
        exact homCast_id (cfrakObj p X) (congrFun ho W) b
      | cons a h x u v g hu hv rest ih =>
        have hcomp1 : Quot.mk (PathRel p X b) (pathMap (PShHom.id X) (.cons a h x u v g hu hv rest)) =
            (cfrakObj p X).comp b (Quot.mk _ (pathMap (PShHom.id X) rest))
              (Quot.mk _ (.cons a h x u v g
                (congrArg (objMap p (PShHom.id X)) hu)
                (congrArg (objMap p (PShHom.id X)) hv) (.nil _))) := rfl
        have hcomp2 : Quot.mk (PathRel p X b) (.cons a h x u v g hu hv rest) =
            (cfrakObj p X).comp b (Quot.mk _ rest)
              (Quot.mk _ (.cons a h x u v g hu hv (.nil _))) := rfl
        rw [hcomp1, hcomp2, ← homCast_comp (cfrakObj p X) (congrFun ho _) (congrFun ho _) (congrFun ho _), ih]
        congr 1
        cases hu; cases hv
        rfl
    exact hgen r

private theorem cfrakMap_comp {C : SmallCat.{u}} (p : CatDiagram.{u} C) {X Y Z : PSh.{u} C}
    (β : PShHom Y Z) (α : PShHom X Y) :
    cfrakMap p (PShHom.comp β α) = PEnrichedFunctor.comp (cfrakMap p β) (cfrakMap p α) := by
  have ho : objMap p (PShHom.comp β α) = fun U => objMap p β (objMap p α U) :=
    objMap_comp p β α
  apply pEnrichedFunctor_ext ho
  intro U V b q
  induction q using Quot.ind with
  | _ r =>
    have hgen : ∀ {A B : ObjQuot p X} (s : CPath p X b A B),
        homCast (cfrakObj p Z) (congrFun ho A) (congrFun ho B) b
          (Quot.mk _ (pathMap (PShHom.comp β α) s)) =
        Quot.mk _ (pathMap β (pathMap α s)) := by
      intro A B s
      induction s with
      | nil W =>
        exact homCast_id (cfrakObj p Z) (congrFun ho W) b
      | cons a h x u v g hu hv rest ih =>
        have hcomp1 : Quot.mk (PathRel p Z b) (pathMap (PShHom.comp β α) (.cons a h x u v g hu hv rest)) =
            (cfrakObj p Z).comp b (Quot.mk _ (pathMap (PShHom.comp β α) rest))
              (Quot.mk _ (.cons a h (β.app a (α.app a x)) u v g
                (congrArg (objMap p (PShHom.comp β α)) hu)
                (congrArg (objMap p (PShHom.comp β α)) hv) (.nil _))) := rfl
        have hcomp2 : Quot.mk (PathRel p Z b) (pathMap β (pathMap α (.cons a h x u v g hu hv rest))) =
            (cfrakObj p Z).comp b (Quot.mk _ (pathMap β (pathMap α rest)))
              (Quot.mk _ (.cons a h (β.app a (α.app a x)) u v g
                (congrArg (objMap p β) (congrArg (objMap p α) hu))
                (congrArg (objMap p β) (congrArg (objMap p α) hv)) (.nil _))) := rfl
        rw [hcomp1, hcomp2, ← homCast_comp (cfrakObj p Z) (congrFun ho _) (congrFun ho _) (congrFun ho _), ih]
        congr 1
        cases hu; cases hv
        rfl
    exact hgen r

/-! ## Section 4: Adjunction `Cfrak ⊣ N'` -/

private def adjToRight {C : SmallCat.{u}} (p : CatDiagram.{u} C)
    {X : PSh.{u} C} {E : PEnrichedCat.{u} C}
    (Φ : PEnrichedFunctor (cfrakObj p X) E) : PShHom X (diagNerveObj p E) where
  app a x :=
    { obj := fun u => Φ.obj (objMk p X a x u)
      map := fun {u v} g =>
        Φ.map.app a (Quot.mk _ (.cons a (C.id a) x u v g rfl rfl (.nil _)))
      map_id := fun u => by
        have h1 : Quot.mk (PathRel p X a)
            (.cons a (C.id a) x u u ((p.obj a).id u) rfl rfl (.nil _)) =
            (cfrakObj p X).id (objMk p X a x u) a :=
          Quot.sound (PathRel.id_rel a (C.id a) x u rfl)
        rw [h1, Φ.map_id]
      map_comp := fun {u v w} g₂ g₁ => by
        have h1 : Quot.mk (PathRel p X a)
            (.cons a (C.id a) x u w ((p.obj a).comp g₂ g₁) rfl rfl (.nil _)) =
            (cfrakObj p X).comp a
              (Quot.mk _ (.cons a (C.id a) x v w g₂ rfl rfl (.nil _)))
              (Quot.mk _ (.cons a (C.id a) x u v g₁ rfl rfl (.nil _))) :=
          Quot.sound (PathRel.symm (PathRel.comp_rel a (C.id a) x u v w g₁ g₂ rfl rfl rfl))
        rw [h1, Φ.map_comp] }
  naturality {a a'} f x := by
    have ho : (fun u' => Φ.obj (objMk p X a' (X.map f x) u')) =
        (fun u' => Φ.obj (objMk p X a x ((p.map f).obj u'))) := by
      funext u'
      exact congrArg Φ.obj (objMk_nat p X f x u')
    apply catFunctor_ext ho
    intro u' v' g'
    have hnat_q : Quot.mk (PathRel p X a')
        (.cons a' (C.id a') (X.map f x) u' v' g' rfl rfl (.nil _)) =
        homCast (cfrakObj p X) (objMk_nat p X f x u').symm (objMk_nat p X f x v').symm a'
          (((cfrakObj p X).Hom (objMk p X a x ((p.map f).obj u'))
            (objMk p X a x ((p.map f).obj v'))).map f
            (Quot.mk _ (.cons a (C.id a) x ((p.map f).obj u') ((p.map f).obj v')
              ((p.map f).map g') rfl rfl (.nil _)))) := by
      have h1 : Quot.mk (PathRel p X a')
          (.cons a' (C.id a') (X.map f x) u' v' g' rfl rfl (.nil _)) =
          Quot.mk (PathRel p X a')
            (.cons a (C.comp f (C.id a')) x ((p.map f).obj u') ((p.map f).obj v')
              ((p.map f).map g')
              ((objMk_nat p X f x u').symm.trans rfl)
              ((objMk_nat p X f x v').symm.trans rfl) (.nil _)) :=
        Quot.sound (PathRel.nat_rel f (C.id a') x u' v' g' rfl rfl)
      rw [h1]
      have hcast_path : ∀ {U₁ U₂ V₁ V₂ : ObjQuot p X} (hU : U₂ = U₁) (hV : V₂ = V₁)
          (h_hom : C.Hom a' a) (heq : C.comp f (C.id a') = h_hom)
          (hu : objMk p X a x ((p.map f).obj u') = U₂)
          (hv : objMk p X a x ((p.map f).obj v') = V₂),
          Quot.mk (PathRel p X a')
            (.cons a (C.comp f (C.id a')) x ((p.map f).obj u') ((p.map f).obj v')
              ((p.map f).map g') (hu.trans hU) (hv.trans hV) (.nil _)) =
          homCast (cfrakObj p X) hU hV a'
            (Quot.mk (PathRel p X a')
              (.cons a h_hom x ((p.map f).obj u') ((p.map f).obj v')
                ((p.map f).map g') hu hv (.nil _))) := by
        intro U₁ U₂ V₁ V₂ hU hV h_hom heq hu hv
        cases hU; cases hV; cases heq; rfl
      have h2 := hcast_path (objMk_nat p X f x u').symm (objMk_nat p X f x v').symm
        (C.comp (C.id a) f) (by rw [C.comp_id, C.id_comp]) rfl rfl
      exact h2
    have hstep := congrArg (Φ.map.app a') hnat_q
    rw [homCast_functor Φ, Φ.map.naturality f] at hstep
    have hcast_eq : ∀ (f₀ g₀ : (p.obj a').Obj → E.Obj) (he : f₀ = g₀)
        (m : (E.Hom (f₀ u') (f₀ v')).obj a') (n : (E.Hom (g₀ u') (g₀ v')).obj a'),
        m = homCast E (congrFun he u').symm (congrFun he v').symm a' n →
        he ▸ m = n := by
      intro f₀ g₀ he m n hm
      cases he
      exact hm
    exact hcast_eq _ _ ho _ _ hstep

private abbrev toLeftObj {C : SmallCat.{u}} (p : CatDiagram.{u} C)
    {X : PSh.{u} C} {E : PEnrichedCat.{u} C}
    (η : PShHom X (diagNerveObj p E)) : ObjQuot p X → E.Obj :=
  Quot.lift
    (fun r => (η.app r.idx r.elem).obj r.pt)
    (fun _ _ h => by
      cases h with
      | step f x u =>
        have hn := η.naturality f x
        exact congrArg (fun F => F.obj u) hn)

private def evalPath {C : SmallCat.{u}} (p : CatDiagram.{u} C)
    {X : PSh.{u} C} {E : PEnrichedCat.{u} C}
    (η : PShHom X (diagNerveObj p E)) (b : C.Obj) :
    {U V : ObjQuot p X} → CPath p X b U V →
    (E.Hom (toLeftObj p η U) (toLeftObj p η V)).obj b
  | _, _, .nil U => E.id (toLeftObj p η U) b
  | _, _, .cons a h x u v g hu hv rest =>
      E.comp b (evalPath p η b rest)
        (homCast E (congrArg (toLeftObj p η) hu) (congrArg (toLeftObj p η) hv) b
          ((E.Hom ((η.app a x).obj u) ((η.app a x).obj v)).map h ((η.app a x).map g)))

private theorem evalPath_append {C : SmallCat.{u}} (p : CatDiagram.{u} C)
    {X : PSh.{u} C} {E : PEnrichedCat.{u} C}
    (η : PShHom X (diagNerveObj p E)) (b : C.Obj)
    {U V W : ObjQuot p X} (q₁ : CPath p X b U V) (q₂ : CPath p X b V W) :
    evalPath p η b (pathAppend q₁ q₂) =
      E.comp b (evalPath p η b q₂) (evalPath p η b q₁) := by
  induction q₁ with
  | nil U =>
    dsimp only [pathAppend, evalPath]
    exact (E.comp_id b _).symm
  | cons a h x u v g hu hv rest ih =>
    dsimp only [pathAppend, evalPath]
    rw [ih, E.comp_assoc]

private theorem evalPath_restrict {C : SmallCat.{u}} (p : CatDiagram.{u} C)
    {X : PSh.{u} C} {E : PEnrichedCat.{u} C}
    (η : PShHom X (diagNerveObj p E)) {b b' : C.Obj} (f : C.Hom b' b)
    {U V : ObjQuot p X} (q : CPath p X b U V) :
    evalPath p η b' (pathRestrict f q) =
      (E.Hom (toLeftObj p η U) (toLeftObj p η V)).map f (evalPath p η b q) := by
  induction q with
  | nil U =>
    dsimp only [pathRestrict, evalPath]
    exact (E.id_nat (toLeftObj p η U) f).symm
  | cons a h x u v g hu hv rest ih =>
    cases hu; cases hv
    dsimp only [pathRestrict, evalPath, homCast]
    rw [E.comp_nat, ih, (E.Hom _ _).map_comp]

private theorem evalPath_resp {C : SmallCat.{u}} (p : CatDiagram.{u} C)
    {X : PSh.{u} C} {E : PEnrichedCat.{u} C}
    (η : PShHom X (diagNerveObj p E)) (b : C.Obj)
    {U V : ObjQuot p X} {q₁ q₂ : CPath p X b U V} (hr : PathRel p X b q₁ q₂) :
    evalPath p η b q₁ = evalPath p η b q₂ := by
  induction hr with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | append_cong _ _ ih₁ ih₂ =>
    rw [evalPath_append, evalPath_append, ih₁, ih₂]
  | id_rel a h x u hu =>
    cases hu
    dsimp only [evalPath, homCast]
    rw [(η.app a x).map_id, E.id_nat, E.id_comp]
  | comp_rel a h x u v w g₁ g₂ hu hv hw =>
    cases hu; cases hv; cases hw
    dsimp only [evalPath, homCast]
    change E.comp b (E.comp b (E.id ((η.app a x).obj w) b) _) _ =
      E.comp b (E.id ((η.app a x).obj w) b) _
    rw [E.id_comp, E.id_comp, ← E.comp_nat]
    exact congrArg ((E.Hom _ _).map h) ((η.app a x).map_comp g₂ g₁).symm
  | nat_rel f h' x u' v' g' hu' hv' =>
    dsimp only [evalPath]
    rw [E.id_comp, E.id_comp]
    have hnat := η.naturality f x
    have hgen : ∀ (F : CatFunctor (p.obj _) (evalCat E _))
        (hF : F = CatFunctor.comp (evalCatRestrict E f)
          (CatFunctor.comp (η.app _ x) (p.map f)))
        (hU : F.obj u' = toLeftObj p η _) (hV : F.obj v' = toLeftObj p η _),
        homCast E hU hV b ((E.Hom (F.obj u') (F.obj v')).map h' (F.map g')) =
        homCast E (congrArg (toLeftObj p η) ((objMk_nat p X f x u').symm.trans hu'))
          (congrArg (toLeftObj p η) ((objMk_nat p X f x v').symm.trans hv')) b
          ((E.Hom ((η.app _ x).obj ((p.map f).obj u'))
            ((η.app _ x).obj ((p.map f).obj v'))).map (C.comp f h')
            ((η.app _ x).map ((p.map f).map g'))) := by
      intro F hF hU hV
      subst hF
      dsimp only [CatFunctor.comp, evalCatRestrict]
      exact congrArg (homCast E hU hV b) (((E.Hom _ _).map_comp f h' _).symm)
    exact hgen (η.app _ (X.map f x)) hnat
      (congrArg (toLeftObj p η) hu') (congrArg (toLeftObj p η) hv')

private def adjToLeft {C : SmallCat.{u}} (p : CatDiagram.{u} C)
    {X : PSh.{u} C} {E : PEnrichedCat.{u} C}
    (η : PShHom X (diagNerveObj p E)) : PEnrichedFunctor (cfrakObj p X) E where
  obj := toLeftObj p η
  map :=
    { app := fun b => Quot.lift (evalPath p η b) (fun _ _ h => evalPath_resp p η b h)
      naturality := fun f q => by
        induction q using Quot.ind with
        | _ r => exact evalPath_restrict p η f r }
  map_id _ _ := rfl
  map_comp b q₂ q₁ := by
    induction q₂ using Quot.ind with
    | _ r₂ =>
      induction q₁ using Quot.ind with
      | _ r₁ => exact evalPath_append p η b r₁ r₂

private theorem adj_right_left {C : SmallCat.{u}} (p : CatDiagram.{u} C)
    {X : PSh.{u} C} {E : PEnrichedCat.{u} C}
    (η : PShHom X (diagNerveObj p E)) :
    adjToRight p (adjToLeft p η) = η := by
  apply pshHom_ext
  intro a x
  apply catFunctor_ext (F := (adjToRight p (adjToLeft p η)).app a x) (G := η.app a x) rfl
  intro u v g
  change E.comp a (E.id ((η.app a x).obj v) a)
    ((E.Hom ((η.app a x).obj u) ((η.app a x).obj v)).map (C.id a) ((η.app a x).map g)) =
    (η.app a x).map g
  rw [E.id_comp, (E.Hom _ _).map_id]

private theorem adj_left_right {C : SmallCat.{u}} (p : CatDiagram.{u} C)
    {X : PSh.{u} C} {E : PEnrichedCat.{u} C}
    (Φ : PEnrichedFunctor (cfrakObj p X) E) :
    adjToLeft p (adjToRight p Φ) = Φ := by
  have ho : toLeftObj p (adjToRight p Φ) = Φ.obj := by
    funext U
    induction U using Quot.ind with
    | _ r => rfl
  apply pEnrichedFunctor_ext ho
  intro U V b q
  induction q using Quot.ind with
  | _ r =>
    have hgen : ∀ {A B : ObjQuot p X} (s : CPath p X b A B),
        homCast E (congrFun ho A) (congrFun ho B) b (evalPath p (adjToRight p Φ) b s) =
          Φ.map.app b (Quot.mk _ s) := by
      intro A B s
      induction s with
      | nil W =>
        dsimp only [evalPath]
        rw [homCast_id]
        exact (Φ.map_id W b).symm
      | cons a h x u v g hu hv rest ih =>
        dsimp only [evalPath]
        rw [← homCast_comp E (congrFun ho _) (congrFun ho _) (congrFun ho _), ih]
        have hstep : Φ.map.app b (Quot.mk (PathRel p X b) (.cons a h x u v g hu hv rest)) =
            E.comp b (Φ.map.app b (Quot.mk _ rest))
              (Φ.map.app b (Quot.mk _ (.cons a h x u v g hu hv (.nil _)))) :=
          Φ.map_comp (x := _) (y := _) (z := _) b (Quot.mk _ rest)
            (Quot.mk _ (.cons a h x u v g hu hv (.nil _)))
        rw [hstep]
        congr 1
        cases hu; cases hv
        dsimp only [homCast]
        have hnat := Φ.map.naturality h
          (Quot.mk (PathRel p X a) (.cons a (C.id a) x u v g rfl rfl (.nil _)))
        change (E.Hom _ _).map h
          (Φ.map.app a (Quot.mk _ (.cons a (C.id a) x u v g rfl rfl (.nil _)))) = _
        rw [← hnat]
        have hrest : ((cfrakObj p X).Hom (objMk p X a x u) (objMk p X a x v)).map h
            (Quot.mk _ (CPath.cons a (C.id a) x u v g rfl rfl (CPath.nil _))) =
            Quot.mk _ (CPath.cons a h x u v g rfl rfl (CPath.nil _)) := by
          change Quot.mk _ (CPath.cons a (C.comp (C.id a) h) x u v g rfl rfl (CPath.nil _)) = _
          rw [C.id_comp]
        rw [hrest]
    exact hgen r

private theorem adj_nat_left {C : SmallCat.{u}} (p : CatDiagram.{u} C)
    {X Y : PSh.{u} C} {E : PEnrichedCat.{u} C}
    (f : PShHom X Y) (Φ : PEnrichedFunctor (cfrakObj p Y) E) :
    adjToRight p (PEnrichedFunctor.comp Φ (cfrakMap p f)) =
      PShHom.comp (adjToRight p Φ) f := by
  apply pshHom_ext
  intro a x
  apply catFunctor_ext rfl
  intro u v g
  rfl

private theorem adj_nat_right {C : SmallCat.{u}} (p : CatDiagram.{u} C)
    {X : PSh.{u} C} {E₁ E₂ : PEnrichedCat.{u} C}
    (G : PEnrichedFunctor E₁ E₂) (Φ : PEnrichedFunctor (cfrakObj p X) E₁) :
    adjToRight p (PEnrichedFunctor.comp G Φ) =
      PShHom.comp (diagNerveMap p G) (adjToRight p Φ) := by
  apply pshHom_ext
  intro a x
  apply catFunctor_ext rfl
  intro u v g
  rfl

end OMA.P_mo_397904

open OMA.S_mo_397904 OMA.P_mo_397904 in
theorem OMA.solution : type_of% @OMA.S_mo_397904.main := by
  intro C p
  exact ⟨diagNerveObj p, diagNerveMap p, cfrakObj p, cfrakMap p,
    diagIsoTo p, diagIsoInv p, adjToRight p, adjToLeft p,
    diagNerveMap_id p, fun G F => diagNerveMap_comp p G F,
    cfrakMap_id p, fun β α => cfrakMap_comp p β α,
    fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun η => adj_right_left p η,
    fun Φ => adj_left_right p Φ,
    fun f Φ => adj_nat_left p f Φ,
    fun G Φ => adj_nat_right p G Φ⟩

