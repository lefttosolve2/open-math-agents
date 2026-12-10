import OMAStatements.S_mo_419215

open OMA.S_mo_419215

namespace OMA.P_mo_419215

lemma funextCat {C D : SmallCat} {F G : Functor C D}
    (ho : F.obj = G.obj)
    (hm : ∀ X Y (f : C.Hom X Y), HEq (F.map f) (G.map f)) : F = G := by
  cases F
  cases G
  dsimp at ho hm
  subst_vars
  congr
  funext X Y f
  exact eq_of_heq (hm X Y f)

lemma shExt {s t : Sketch} {F G : SketchHom s t} (h : F.functor = G.functor) : F = G := by
  cases F
  cases G
  dsimp at h
  subst_vars
  rfl

lemma ntExt {C D : SmallCat} {F G F' G' : Functor C D}
    (hf : F = F') (hg : G = G') (a : NatTrans F G) (b : NatTrans F' G')
    (h : ∀ X, HEq (a.app X) (b.app X)) : HEq a b := by
  subst F'
  subst G'
  apply heq_of_eq
  cases a
  cases b
  congr
  funext X
  exact eq_of_heq (h X)

def uncurryFun {s t u : Sketch} (G : SketchHom s (homSketch t u)) :
    Functor (tensorSketch s t).cat u.cat where
  obj p := (G.functor.obj p.1).functor.obj p.2
  map {p q} f := u.cat.comp ((G.functor.map f.1).app p.2) ((G.functor.obj q.1).functor.map f.2)
  map_id p := by
    change u.cat.comp ((G.functor.map (s.cat.id p.1)).app p.2)
      ((G.functor.obj p.1).functor.map (t.cat.id p.2)) = _
    rw [G.functor.map_id, (G.functor.obj p.1).functor.map_id]
    exact u.cat.id_comp _
  map_comp {p q r} f g := by
    change u.cat.comp ((G.functor.map (s.cat.comp f.1 g.1)).app p.2)
      ((G.functor.obj r.1).functor.map (t.cat.comp f.2 g.2)) = _
    rw [G.functor.map_comp, (G.functor.obj r.1).functor.map_comp]
    change u.cat.comp (u.cat.comp ((G.functor.map f.1).app p.2) ((G.functor.map g.1).app p.2))
      (u.cat.comp ((G.functor.obj r.1).functor.map f.2) ((G.functor.obj r.1).functor.map g.2)) =
      u.cat.comp (u.cat.comp ((G.functor.map f.1).app p.2) ((G.functor.obj q.1).functor.map f.2))
      (u.cat.comp ((G.functor.map g.1).app q.2) ((G.functor.obj r.1).functor.map g.2))
    simp only [u.cat.comp_assoc]
    rw [← u.cat.comp_assoc ((G.functor.map g.1).app p.2), ← (G.functor.map g.1).naturality f.2, u.cat.comp_assoc]

lemma uncurryLeft {s t u : Sketch} (G : SketchHom s (homSketch t u)) (a : s.cat.Obj) :
    functorComp (leftSlice s.cat t.cat a) (uncurryFun G) = (G.functor.obj a).functor := by
  apply funextCat
  · rfl
  all_goals intro X Y f
  apply heq_of_eq
  change u.cat.comp ((G.functor.map (s.cat.id a)).app X) _ = _
  rw [G.functor.map_id]
  exact u.cat.id_comp _

lemma uncurryRight {s t u : Sketch} (G : SketchHom s (homSketch t u)) (b : t.cat.Obj) :
    functorComp (rightSlice s.cat t.cat b) (uncurryFun G) =
      functorComp G.functor (evalFunctor t u b) := by
  apply funextCat
  · rfl
  all_goals intro X Y f
  apply heq_of_eq
  change u.cat.comp ((G.functor.map f).app b) ((G.functor.obj Y).functor.map (t.cat.id b)) = _
  rw [(G.functor.obj Y).functor.map_id, u.cat.comp_id]
  rfl

def uncurrySketch {s t u : Sketch} (G : SketchHom s (homSketch t u)) :
    SketchHom (tensorSketch s t) u where
  functor := uncurryFun G
  pres_cones c hc := by
    rcases hc with ⟨a, d, hd, rfl⟩ | ⟨b, d, hd, rfl⟩
    · change u.cones _ (mapCone (functorComp (leftSlice s.cat t.cat a) (uncurryFun G)) d)
      rw [uncurryLeft]
      exact (G.functor.obj a).pres_cones d hd
    · change u.cones _ (mapCone (functorComp (rightSlice s.cat t.cat b) (uncurryFun G)) d)
      rw [uncurryRight]
      exact G.pres_cones d hd b
  pres_cocones c hc := by
    rcases hc with ⟨a, d, hd, rfl⟩ | ⟨b, d, hd, rfl⟩
    · change u.cocones _ (mapCocone (functorComp (leftSlice s.cat t.cat a) (uncurryFun G)) d)
      rw [uncurryLeft]
      exact (G.functor.obj a).pres_cocones d hd
    · change u.cocones _ (mapCocone (functorComp (rightSlice s.cat t.cat b) (uncurryFun G)) d)
      rw [uncurryRight]
      exact G.pres_cocones d hd b

lemma curry_inverse {s t u : Sketch} (G : SketchHom s (homSketch t u)) :
    sketchCurry s t u (uncurrySketch G) = G := by
  apply shExt
  apply funextCat
  · funext a
    apply shExt
    exact uncurryLeft G a
  · intro X Y f
    apply ntExt (uncurryLeft G X) (uncurryLeft G Y)
    intro b
    apply heq_of_eq
    change u.cat.comp ((G.functor.map f).app b) ((G.functor.obj Y).functor.map (t.cat.id b)) = _
    rw [(G.functor.obj Y).functor.map_id, u.cat.comp_id]

lemma uncurry_inverse {s t u : Sketch} (F : SketchHom (tensorSketch s t) u) :
    uncurrySketch (sketchCurry s t u F) = F := by
  apply shExt
  apply funextCat
  · rfl
  all_goals intro X Y f
  apply heq_of_eq
  change u.cat.comp (@OMA.S_mo_419215.Functor.map _ _ F.functor X (Y.1,X.2) (f.1, t.cat.id X.2))
    (@OMA.S_mo_419215.Functor.map _ _ F.functor (Y.1,X.2) Y (s.cat.id Y.1, f.2)) = _
  have h := @OMA.S_mo_419215.Functor.map_comp _ _ F.functor X (Y.1,X.2) Y
    (f.1, t.cat.id X.2) (s.cat.id Y.1, f.2)
  refine h.symm.trans (congrArg (@OMA.S_mo_419215.Functor.map _ _ F.functor X Y) ?_)
  exact Prod.ext (s.cat.comp_id _) (t.cat.id_comp _)

lemma pullModel {s t : Sketch} (G : SketchHom s t) (F : TypeFunctor t.cat)
    (h : IsModel t F) : IsModel s (pullbackTypeFunctor G.functor F) :=
  ⟨fun J c hc => h.1 J _ (G.pres_cones c hc), fun J c hc => h.2 J _ (G.pres_cocones c hc)⟩

end OMA.P_mo_419215

open OMA.P_mo_419215

theorem OMA.solution : type_of% @OMA.S_mo_419215.main := by
  refine ⟨?_, ?_, fun s t G F h => pullModel G F h, ?_, ?_⟩
  · intro s t u
    exact ⟨fun a b h => (uncurry_inverse a).symm.trans ((congrArg uncurrySketch h).trans (uncurry_inverse b)),
      fun G => ⟨uncurrySketch G, curry_inverse G⟩⟩
  · intro s t
    refine ⟨rfl, ?_, rfl⟩
    apply shExt
    apply funextCat
    · funext p
      cases p with
      | mk a b => cases b; rfl
    · intro X Y f
      cases X with
      | mk a b =>
        cases Y with
        | mk c d =>
          cases b
          cases d
          cases f with
          | mk x y => cases y; rfl
  · intro s t F
    constructor
    · intro h
      exact ⟨fun a => ⟨fun J c hc => h.1 J _ (Or.inl ⟨a,c,hc,rfl⟩),
        fun J c hc => h.2 J _ (Or.inl ⟨a,c,hc,rfl⟩)⟩,
        fun b => ⟨fun J c hc => h.1 J _ (Or.inr ⟨b,c,hc,rfl⟩),
        fun J c hc => h.2 J _ (Or.inr ⟨b,c,hc,rfl⟩)⟩⟩
    · rintro ⟨ha,hb⟩
      constructor <;> intro J c hc <;> rcases hc with ⟨a,d,hd,rfl⟩ | ⟨b,d,hd,rfl⟩
      · exact (ha a).1 J d hd
      · exact (hb b).1 J d hd
      · exact (ha a).2 J d hd
      · exact (hb b).2 J d hd
  · refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro J c hc
      rcases hc with ⟨rfl,rfl⟩
      intro W p hp
      refine ⟨fun w => (p false w, p true w), ?_, ?_⟩
      · intro j w
        cases j <;> rfl
      · intro h hh
        funext w
        exact Prod.ext (hh false w) (hh true w)
    · intro J c hc
      rcases hc with ⟨rfl,rfl⟩
      intro W q hq
      refine ⟨Sum.elim (q false) (q true), ?_, ?_⟩
      · intro j x
        cases j <;> rfl
      · intro h hh
        funext x
        cases x with
        | inl x => exact hh false x
        | inr x => exact hh true x
    · intro J c hc
      rcases hc with ⟨rfl,rfl⟩
      intro W p hp
      refine ⟨fun w => (p false w, p true w), ?_, ?_⟩
      · intro j w
        cases j <;> rfl
      · intro h hh
        funext w
        exact Prod.ext (hh false w) (hh true w)
    · intro h
      have hh := h.2 pairIndexCat pcsCoprodCocone ⟨rfl,rfl⟩ Bool (fun j _ => j) (by
        intro j k u x
        exact u.down.symm)
      obtain ⟨f,hf,_⟩ := hh
      have ha : f () = false := hf false false
      have hb : f () = true := hf true Nat.zero
      rw [ha] at hb
      cases hb
    · intro J c hc
      rcases hc with ⟨rfl,rfl⟩
      intro W q hq
      refine ⟨Sum.elim (q false) (q true), ?_, ?_⟩
      · intro j x
        cases j <;> rfl
      · intro h hh
        funext x
        cases x with
        | inl x => exact hh false x
        | inr x => exact hh true x
    · intro h
      let p : ∀ j : pairIndexCat.Obj, Unit → badLimModel.obj (pcsProdCone.diag.obj j) :=
        fun j => match j with
        | false => fun _ => true
        | true => fun _ => Nat.zero
      obtain ⟨f,hf,_⟩ := h.1 pairIndexCat pcsProdCone ⟨rfl,rfl⟩ Unit p (by
        intro j k u w
        cases u with
        | up h => subst h; cases j <;> rfl)
      have hh : false = true := hf false ()
      cases hh
