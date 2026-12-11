import OMAStatements.S_mo_511568

namespace OMA.P_mo_511568

open OMA.S_mo_511568

/-! ### Helper Utilities -/

private lemma natTrans_ext {C : SmallCat} {P Q : Presheaf C} {α β : NatTrans P Q}
    (h : ∀ X x, α.app X x = β.app X x) : α = β := by
  cases α
  cases β
  have happ : ∀ X, _ = _ := fun X => funext (h X)
  have hfun := funext happ
  cases hfun
  rfl

private lemma bijective_comp_equiv_iff {α β γ : Type*} (f : α → β) (g : β → γ) (g_inv : γ → β)
    (hfg : ∀ b, g_inv (g b) = b) (hgf : ∀ c, g (g_inv c) = c) :
    (Function.Injective f ↔ Function.Injective (g ∘ f)) ∧
    (Function.Bijective f ↔ Function.Bijective (g ∘ f)) := by
  have hg_inj : Function.Injective g := fun b1 b2 h => by
    have := congrArg g_inv h
    rw [hfg, hfg] at this
    exact this
  have h_inj : Function.Injective f ↔ Function.Injective (g ∘ f) := by
    constructor
    · intro hf a1 a2 h
      exact hf (hg_inj h)
    · intro hgf' a1 a2 h
      exact hgf' (congrArg g h)
  have h_surj : Function.Surjective f ↔ Function.Surjective (g ∘ f) := by
    constructor
    · intro hf c
      obtain ⟨a, ha⟩ := hf (g_inv c)
      exact ⟨a, by simp only [Function.comp_apply, ha, hgf]⟩
    · intro hgf' b
      obtain ⟨a, ha⟩ := hgf' (g b)
      exact ⟨a, hg_inj ha⟩
  exact ⟨h_inj, ⟨fun ⟨hi, hs⟩ => ⟨h_inj.mp hi, h_surj.mp hs⟩,
                 fun ⟨hi, hs⟩ => ⟨h_inj.mpr hi, h_surj.mpr hs⟩⟩⟩

/-! ### Section 1: Part 1 (`Lan_F ⊣ F*` and Representable Unit) -/

private lemma lan_adj_left {C D : SmallCat} (F : CatFunctor C D)
    (X : Presheaf C) (Y : Presheaf D) (α : NatTrans (lan F X) Y) :
    lanAdjBackward F X Y (lanAdjForward F X Y α) = α := by
  apply natTrans_ext
  intro d q
  induction q using Quot.ind with
  | _ p =>
  rcases p with ⟨c, g, x⟩
  change Y.map g (α.app (F.obj c) ((lanUnit F X).app c x)) = α.app d (Quot.mk (LanRel F X d) ⟨c, g, x⟩)
  rw [α.naturality g ((lanUnit F X).app c x)]
  congr 1
  change Quot.mk (LanRel F X d) ⟨c, D.comp g (D.id (F.obj c)), x⟩ =
    Quot.mk (LanRel F X d) ⟨c, g, x⟩
  rw [D.comp_id g]

private lemma lan_adj_right {C D : SmallCat} (F : CatFunctor C D)
    (X : Presheaf C) (Y : Presheaf D) (β : NatTrans X (precomp F Y)) :
    lanAdjForward F X Y (lanAdjBackward F X Y β) = β := by
  apply natTrans_ext
  intro c x
  change Y.map (D.id (F.obj c)) (β.app c x) = β.app c x
  exact Y.map_id (F.obj c) (β.app c x)

private def lanYonedaFwd {C D : SmallCat} (F : CatFunctor C D) (v : C.Obj) (d : D.Obj) :
    (lan F (yoneda C v)).obj d → D.Hom d (F.obj v) :=
  Quot.lift
    (fun p => D.comp p.2.1 (F.map p.2.2))
    (fun _ _ r => by
      cases r with
      | step f g h =>
          change D.comp (D.comp g (F.map f)) (F.map h) = D.comp g (F.map (C.comp f h))
          rw [F.map_comp f h, D.assoc g (F.map f) (F.map h)])

private def lanYonedaBwd {C D : SmallCat} (F : CatFunctor C D) (v : C.Obj) (d : D.Obj)
    (h : D.Hom d (F.obj v)) : (lan F (yoneda C v)).obj d :=
  Quot.mk (LanRel F (yoneda C v) d) ⟨v, h, C.id v⟩

private lemma lanYoneda_left {C D : SmallCat} (F : CatFunctor C D) (v : C.Obj) (d : D.Obj)
    (q : (lan F (yoneda C v)).obj d) :
    lanYonedaBwd F v d (lanYonedaFwd F v d q) = q := by
  induction q using Quot.ind with
  | _ p =>
  rcases p with ⟨c, g, f⟩
  change Quot.mk (LanRel F (yoneda C v) d) ⟨v, D.comp g (F.map f), C.id v⟩ =
    Quot.mk (LanRel F (yoneda C v) d) ⟨c, g, f⟩
  have hstep : Quot.mk (LanRel F (yoneda C v) d) ⟨v, D.comp g (F.map f), C.id v⟩ =
      Quot.mk (LanRel F (yoneda C v) d) ⟨c, g, C.comp f (C.id v)⟩ :=
    Quot.sound (LanRel.step (X := yoneda C v) f g (C.id v))
  rw [hstep, C.comp_id f]

private lemma lanYoneda_right {C D : SmallCat} (F : CatFunctor C D) (v : C.Obj) (d : D.Obj)
    (h : D.Hom d (F.obj v)) :
    lanYonedaFwd F v d (lanYonedaBwd F v d h) = h := by
  change D.comp h (F.map (C.id v)) = h
  rw [F.map_id v, D.comp_id h]

private lemma lanUnit_yoneda_char {C D : SmallCat} (F : CatFunctor C D) (v : C.Obj) :
    ((lanUnit F (yoneda C v)).IsMonic ↔
      ∀ u : C.Obj, Function.Injective (F.map (X := u) (Y := v))) ∧
    ((lanUnit F (yoneda C v)).IsIso ↔
      ∀ u : C.Obj, Function.Bijective (F.map (X := u) (Y := v))) := by
  let fwd (u : C.Obj) : (precomp F (lan F (yoneda C v))).obj u → D.Hom (F.obj u) (F.obj v) :=
    lanYonedaFwd F v (F.obj u)
  let bwd (u : C.Obj) : D.Hom (F.obj u) (F.obj v) → (precomp F (lan F (yoneda C v))).obj u :=
    lanYonedaBwd F v (F.obj u)
  have hcomp : ∀ u : C.Obj,
      (fwd u) ∘ ((lanUnit F (yoneda C v)).app u) = F.map (X := u) (Y := v) := fun u =>
    funext fun f => by
      change D.comp (D.id (F.obj u)) (F.map f) = F.map f
      exact D.id_comp (F.map f)
  constructor
  · constructor
    · intro h u
      have heq := (bijective_comp_equiv_iff
        ((lanUnit F (yoneda C v)).app u) (fwd u) (bwd u)
        (lanYoneda_left F v (F.obj u)) (lanYoneda_right F v (F.obj u))).1
      rw [← hcomp u]
      exact heq.mp (h u)
    · intro h u
      have heq := (bijective_comp_equiv_iff
        ((lanUnit F (yoneda C v)).app u) (fwd u) (bwd u)
        (lanYoneda_left F v (F.obj u)) (lanYoneda_right F v (F.obj u))).1
      exact heq.mpr (by rw [hcomp u]; exact h u)
  · constructor
    · intro h u
      have heq := (bijective_comp_equiv_iff
        ((lanUnit F (yoneda C v)).app u) (fwd u) (bwd u)
        (lanYoneda_left F v (F.obj u)) (lanYoneda_right F v (F.obj u))).2
      rw [← hcomp u]
      exact heq.mp (h u)
    · intro h u
      have heq := (bijective_comp_equiv_iff
        ((lanUnit F (yoneda C v)).app u) (fwd u) (bwd u)
        (lanYoneda_left F v (F.obj u)) (lanYoneda_right F v (F.obj u))).2
      exact heq.mpr (by rw [hcomp u]; exact h u)

/-! ### Section 2: Part 2 (Normal Forms for `FreeExtCat`, Promotion, and Edge-Locality) -/

private inductive NFPath {C D : SmallCat} (F : PshFunctor C D) :
    FreeExtOb F → FreeExtOb F → Type where
  | baseEnd {X Y : C.Obj} (f : C.Hom X Y) : NFPath F (.inl X) (.inl Y)
  | baseStep {X v : C.Obj} {Z : FreeExtOb F} (f : C.Hom X v) (hv : IsFailureLocus F v)
      (rest : NFPath F (.inr ⟨(v, true), hv⟩) Z) : NFPath F (.inl X) Z
  | carrEnd {A B : CarrOb F} (α : (CarrCat F).Hom A B) : NFPath F (.inr A) (.inr B)
  | carrStep {A : CarrOb F} {v : C.Obj} {Z : FreeExtOb F} (hv : IsFailureLocus F v)
      (α : (CarrCat F).Hom A ⟨(v, false), hv⟩)
      (rest : NFPath F (.inl v) Z) : NFPath F (.inr A) Z

private def nfId {C D : SmallCat} (F : PshFunctor C D) : ∀ X : FreeExtOb F, NFPath F X X
  | .inl X => .baseEnd (C.id X)
  | .inr A => .carrEnd ((CarrCat F).id A)

private def nfConsGen {C D : SmallCat} {F : PshFunctor C D} :
    ∀ {X Y Z : FreeExtOb F}, FreeExtGen F X Y → NFPath F Y Z → NFPath F X Z
  | _, _, _, .ofBase f, .baseEnd g => .baseEnd (C.comp f g)
  | _, _, _, .ofBase f, .baseStep g hv rest => .baseStep (C.comp f g) hv rest
  | _, _, _, .ofCarr α, .carrEnd β => .carrEnd ((CarrCat F).comp α β)
  | _, _, _, .ofCarr α, .carrStep hv β rest => .carrStep hv ((CarrCat F).comp α β) rest
  | _, _, _, .anchorQ v hv, rest => .baseStep (C.id v) hv rest
  | _, _, _, .anchorK v hv, rest => .carrStep hv ((CarrCat F).id _) rest

private def nfEval {C D : SmallCat} {F : PshFunctor C D} :
    ∀ {X Y Z : FreeExtOb F}, FreeExtPath F X Y → NFPath F Y Z → NFPath F X Z
  | _, _, _, .nil _, acc => acc
  | _, _, _, .cons e p, acc => nfConsGen e (nfEval p acc)

private lemma nfEval_append {C D : SmallCat} {F : PshFunctor C D}
    {W X Y Z : FreeExtOb F} (p : FreeExtPath F W X) (q : FreeExtPath F X Y) (acc : NFPath F Y Z) :
    nfEval (p.append q) acc = nfEval p (nfEval q acc) := by
  induction p with
  | nil _ => rfl
  | cons e p ih => exact congrArg (nfConsGen e) (ih q)

private lemma nfConsGen_base_id {C D : SmallCat} {F : PshFunctor C D}
    {X : C.Obj} {Z : FreeExtOb F} (acc : NFPath F (.inl X) Z) :
    nfConsGen (.ofBase (C.id X)) acc = acc := by
  cases acc with
  | baseEnd g => exact congrArg NFPath.baseEnd (C.id_comp g)
  | baseStep g hv rest => exact congrArg (fun h => NFPath.baseStep h hv rest) (C.id_comp g)

private lemma nfConsGen_base_comp {C D : SmallCat} {F : PshFunctor C D}
    {X Y W : C.Obj} {Z : FreeExtOb F} (f : C.Hom X Y) (g : C.Hom Y W) (acc : NFPath F (.inl W) Z) :
    nfConsGen (.ofBase (C.comp f g)) acc =
      nfConsGen (.ofBase f) (nfConsGen (.ofBase g) acc) := by
  cases acc with
  | baseEnd h => exact congrArg NFPath.baseEnd (C.assoc f g h)
  | baseStep h hv rest => exact congrArg (fun k => NFPath.baseStep k hv rest) (C.assoc f g h)

private lemma nfConsGen_carr_id {C D : SmallCat} {F : PshFunctor C D}
    {A : CarrOb F} {Z : FreeExtOb F} (acc : NFPath F (.inr A) Z) :
    nfConsGen (.ofCarr ((CarrCat F).id A)) acc = acc := by
  cases acc <;> rfl

private lemma nfConsGen_carr_comp {C D : SmallCat} {F : PshFunctor C D}
    {A B E : CarrOb F} {Z : FreeExtOb F} (α : (CarrCat F).Hom A B) (β : (CarrCat F).Hom B E)
    (acc : NFPath F (.inr E) Z) :
    nfConsGen (.ofCarr ((CarrCat F).comp α β)) acc =
      nfConsGen (.ofCarr α) (nfConsGen (.ofCarr β) acc) := by
  cases acc <;> rfl

private lemma nfEval_rel {C D : SmallCat} {F : PshFunctor C D}
    {X Y : FreeExtOb F} {p1 p2 : FreeExtPath F X Y} (h : FreeExtRel F p1 p2) :
    ∀ {Z : FreeExtOb F} (acc : NFPath F Y Z), nfEval p1 acc = nfEval p2 acc := by
  induction h with
  | base_id _ => intro _ acc; exact nfConsGen_base_id acc
  | base_comp f g => intro _ acc; exact nfConsGen_base_comp f g acc
  | carr_id _ => intro _ acc; exact nfConsGen_carr_id acc
  | carr_comp α β => intro _ acc; exact nfConsGen_carr_comp α β acc
  | congr_left p _ ih =>
      intro _ acc
      rw [nfEval_append, nfEval_append, ih acc]
  | congr_right q _ ih =>
      intro _ acc
      rw [nfEval_append, nfEval_append, ih (nfEval q acc)]

private def toNF {C D : SmallCat} {F : PshFunctor C D} {X Y : FreeExtOb F} :
    (FreeExtCat F).Hom X Y → NFPath F X Y :=
  Quot.lift (fun p => nfEval p (nfId F Y)) (fun _ _ h => nfEval_rel h (nfId F Y))

private def nfAnchors {C D : SmallCat} {F : PshFunctor C D} :
    ∀ {X Y : FreeExtOb F}, NFPath F X Y → Nat
  | _, _, .baseEnd _ => 0
  | _, _, .baseStep _ _ rest => 1 + nfAnchors rest
  | _, _, .carrEnd _ => 0
  | _, _, .carrStep _ _ rest => 1 + nfAnchors rest

private def genAnchors {C D : SmallCat} {F : PshFunctor C D} :
    ∀ {X Y : FreeExtOb F}, FreeExtGen F X Y → Nat
  | _, _, .ofBase _ => 0
  | _, _, .ofCarr _ => 0
  | _, _, .anchorK _ _ => 1
  | _, _, .anchorQ _ _ => 1

private def pathAnchors {C D : SmallCat} {F : PshFunctor C D} :
    ∀ {X Y : FreeExtOb F}, FreeExtPath F X Y → Nat
  | _, _, .nil _ => 0
  | _, _, .cons e p => genAnchors e + pathAnchors p

private lemma nfAnchors_consGen {C D : SmallCat} {F : PshFunctor C D}
    {X Y Z : FreeExtOb F} (e : FreeExtGen F X Y) (acc : NFPath F Y Z) :
    nfAnchors (nfConsGen e acc) = genAnchors e + nfAnchors acc := by
  cases e <;> cases acc <;> simp [nfConsGen, nfAnchors, genAnchors]

private lemma nfAnchors_eval {C D : SmallCat} {F : PshFunctor C D}
    {X Y Z : FreeExtOb F} (p : FreeExtPath F X Y) (acc : NFPath F Y Z) :
    nfAnchors (nfEval p acc) = pathAnchors p + nfAnchors acc := by
  induction p with
  | nil _ => simp [nfEval, pathAnchors]
  | cons e p ih =>
      simp only [nfEval, pathAnchors, nfAnchors_consGen, ih, Nat.add_assoc]

private lemma pathAnchors_append {C D : SmallCat} {F : PshFunctor C D}
    {X Y Z : FreeExtOb F} (p : FreeExtPath F X Y) (q : FreeExtPath F Y Z) :
    pathAnchors (p.append q) = pathAnchors p + pathAnchors q := by
  induction p with
  | nil _ => simp [FreeExtPath.append, pathAnchors]
  | cons e p ih =>
      change genAnchors e + pathAnchors (p.append q) = genAnchors e + pathAnchors p + pathAnchors q
      rw [ih, Nat.add_assoc]

private lemma nfAnchors_id {C D : SmallCat} (F : PshFunctor C D) (X : FreeExtOb F) :
    nfAnchors (nfId F X) = 0 := by
  cases X <;> rfl

private lemma nfAnchors_comp {C D : SmallCat} {F : PshFunctor C D}
    {X Y Z : FreeExtOb F} (h1 : (FreeExtCat F).Hom X Y) (h2 : (FreeExtCat F).Hom Y Z) :
    nfAnchors (toNF ((FreeExtCat F).comp h1 h2)) =
      nfAnchors (toNF h1) + nfAnchors (toNF h2) := by
  induction h1 using Quot.ind with
  | _ p =>
  induction h2 using Quot.ind with
  | _ q =>
  change nfAnchors (nfEval (p.append q) (nfId F Z)) =
    nfAnchors (nfEval p (nfId F Y)) + nfAnchors (nfEval q (nfId F Z))
  rw [nfAnchors_eval, nfAnchors_eval, nfAnchors_eval, nfAnchors_id, nfAnchors_id,
      pathAnchors_append, Nat.add_zero, Nat.add_zero, Nat.add_zero]

private lemma toNF_promote {C D : SmallCat} (F : PshFunctor C D) {X Y : C.Obj} (f : C.Hom X Y) :
    toNF ((promote F).map f) = .baseEnd f := by
  change NFPath.baseEnd (C.comp f (C.id Y)) = NFPath.baseEnd f
  rw [C.comp_id f]

private lemma promote_faithful {C D : SmallCat} (F : PshFunctor C D) :
    (promote F).Faithful := by
  intro X Y f g h
  have hnf := congrArg toNF h
  rw [toNF_promote, toNF_promote] at hnf
  cases hnf
  rfl

private def nfToPath {C D : SmallCat} {F : PshFunctor C D} :
    ∀ {X Y : FreeExtOb F}, NFPath F X Y → FreeExtPath F X Y
  | _, _, .baseEnd f => .cons (.ofBase f) (.nil _)
  | _, _, .baseStep f hv rest => .cons (.ofBase f) (.cons (.anchorQ _ hv) (nfToPath rest))
  | _, _, .carrEnd α => .cons (.ofCarr α) (.nil _)
  | _, _, .carrStep hv α rest => .cons (.ofCarr α) (.cons (.anchorK _ hv) (nfToPath rest))

private lemma nfEval_nfToPath_eq {C D : SmallCat} {F : PshFunctor C D} :
    ∀ {X Y : FreeExtOb F} (p : FreeExtPath F X Y),
      Quot.mk (FreeExtRel F) p = Quot.mk (FreeExtRel F) (nfToPath (nfEval p (nfId F Y))) := by
  have hcons : ∀ {X Y Z : FreeExtOb F} (e : FreeExtGen F X Y) (nf : NFPath F Y Z),
      Quot.mk (FreeExtRel F) (.cons e (nfToPath nf)) =
        Quot.mk (FreeExtRel F) (nfToPath (nfConsGen e nf)) := by
    intro X Y Z e nf
    cases e with
    | ofBase f =>
        cases nf with
        | baseEnd g => exact (Quot.sound (.base_comp f g)).symm
        | baseStep g hv rest =>
            exact (Quot.sound (.congr_right (.cons (.anchorQ _ hv) (nfToPath rest)) (.base_comp f g))).symm
    | ofCarr α =>
        cases nf with
        | carrEnd β => exact (Quot.sound (.carr_comp α β)).symm
        | carrStep hv β rest =>
            exact (Quot.sound (.congr_right (.cons (.anchorK _ hv) (nfToPath rest)) (.carr_comp α β))).symm
    | anchorQ v hv =>
        exact (Quot.sound (.congr_right (.cons (.anchorQ v hv) (nfToPath nf)) (.base_id v))).symm
    | anchorK v hv =>
        exact (Quot.sound (.congr_right (.cons (.anchorK v hv) (nfToPath nf)) (.carr_id _))).symm
  intro X Y p
  induction p with
  | nil X =>
      cases X with
      | inl x => exact (Quot.sound (.base_id x)).symm
      | inr a => exact (Quot.sound (.carr_id a)).symm
  | cons e p ih =>
      have hstep : Quot.mk (FreeExtRel F) (.cons e p) =
          Quot.mk (FreeExtRel F) (.cons e (nfToPath (nfEval p (nfId F _)))) :=
        congrArg (fun h => (FreeExtCat F).comp (Quot.mk _ (.cons e (.nil _))) h) ih
      exact Eq.trans hstep (hcons e (nfEval p (nfId F _)))

private lemma eq_of_toNF_eq {C D : SmallCat} {F : PshFunctor C D}
    {X Y : FreeExtOb F} {h1 h2 : (FreeExtCat F).Hom X Y}
    (heq : toNF h1 = toNF h2) : h1 = h2 := by
  induction h1 using Quot.ind with
  | _ p1 =>
  induction h2 using Quot.ind with
  | _ p2 =>
  rw [nfEval_nfToPath_eq p1, nfEval_nfToPath_eq p2]
  exact congrArg (fun nf => Quot.mk (FreeExtRel F) (nfToPath nf)) heq

private lemma promote_reflects_iso {C D : SmallCat} (F : PshFunctor C D)
    (X Y : C.Obj) (f : C.Hom X Y)
    (hiso : ∃ g : (FreeExtCat F).Hom (Sum.inl Y) (Sum.inl X),
      (FreeExtCat F).comp ((promote F).map f) g = (FreeExtCat F).id (Sum.inl X) ∧
      (FreeExtCat F).comp g ((promote F).map f) = (FreeExtCat F).id (Sum.inl Y)) :
    ∃ g : C.Hom Y X, C.comp f g = C.id X ∧ C.comp g f = C.id Y := by
  rcases hiso with ⟨g, hfg, hgf⟩
  have hanc := congrArg (fun h => nfAnchors (toNF h)) hfg
  rw [nfAnchors_comp ((promote F).map f) g, toNF_promote] at hanc
  change 0 + nfAnchors (toNF g) = 0 at hanc
  rw [Nat.zero_add] at hanc
  cases hgnf : toNF g with
  | baseEnd g' =>
      have hg_eq : g = (promote F).map g' :=
        eq_of_toNF_eq (Eq.trans hgnf (toNF_promote F g').symm)
      rw [hg_eq] at hfg hgf
      refine ⟨g', ?_, ?_⟩
      · apply promote_faithful F
        rw [(promote F).map_comp f g', (promote F).map_id X]
        exact hfg
      · apply promote_faithful F
        rw [(promote F).map_comp g' f, (promote F).map_id Y]
        exact hgf
  | baseStep _ _ rest =>
      rw [hgnf] at hanc
      simp [nfAnchors] at hanc

private def nfCollapseBase {C D : SmallCat} {F : PshFunctor C D} :
    ∀ {X Y : C.Obj}, NFPath F (.inl X) (.inl Y) → C.Hom X Y
  | _, _, .baseEnd f => f
  | _, _, .baseStep (v := v) f _ (.carrStep (v := w) _ α rest) =>
      let m : C.Hom v w :=
        (kernelProj1 F w).app v (α.app v ((imageQuot F v).app v (C.id v)))
      C.comp f (C.comp m (nfCollapseBase rest))
termination_by _ _ nf => nfAnchors nf
decreasing_by
  simp [nfAnchors]
  omega

private lemma edge_locality {C D : SmallCat} (F : PshFunctor C D) (X Y : C.Obj) :
    Nonempty ((FreeExtCat F).Hom (Sum.inl X) (Sum.inl Y)) ↔ Nonempty (C.Hom X Y) := by
  constructor
  · rintro ⟨h⟩
    exact ⟨nfCollapseBase (toNF h)⟩
  · rintro ⟨f⟩
    exact ⟨(promote F).map f⟩

private lemma extendFunctor_compat {C D : SmallCat} (F : PshFunctor C D)
    {X Y : C.Obj} (f : C.Hom X Y) :
    ((extendFunctor F).map ((promote F).map f)).app = (F.map f).app := by
  rfl

/-! ### Section 3: Part 3 (Q2 — Complete Stabilization Classification) -/

private lemma realYoneda_left {C D : SmallCat} (F : PshFunctor C D) (v : C.Obj) (d : D.Obj)
    (q : (real F (yoneda C v)).obj d) :
    (realYonedaBwd F v).app d ((realYonedaFwd F v).app d q) = q := by
  induction q using Quot.ind with
  | _ p =>
  rcases p with ⟨c, s, f⟩
  change Quot.mk (RealRel F (yoneda C v) d) ⟨v, (F.map f).app d s, C.id v⟩ =
    Quot.mk (RealRel F (yoneda C v) d) ⟨c, s, f⟩
  have hstep : Quot.mk (RealRel F (yoneda C v) d) ⟨v, (F.map f).app d s, C.id v⟩ =
      Quot.mk (RealRel F (yoneda C v) d) ⟨c, s, C.comp f (C.id v)⟩ :=
    Quot.sound (RealRel.step (P := yoneda C v) f s (C.id v))
  rw [hstep, C.comp_id f]

private lemma realYoneda_right {C D : SmallCat} (F : PshFunctor C D) (v : C.Obj) (d : D.Obj)
    (s : (F.obj v).obj d) :
    (realYonedaFwd F v).app d ((realYonedaBwd F v).app d s) = s := by
  change (F.map (C.id v)).app d s = s
  rw [F.map_id v]
  rfl

private lemma realUnit_yoneda_char {C D : SmallCat} (F : PshFunctor C D) (v : C.Obj) :
    ((realUnit F (yoneda C v)).IsMonic ↔
      ∀ u : C.Obj, Function.Injective (F.map (X := u) (Y := v))) ∧
    ((realUnit F (yoneda C v)).IsIso ↔
      ∀ u : C.Obj, Function.Bijective (F.map (X := u) (Y := v))) := by
  let fwd (u : C.Obj) (α : (nerve F (real F (yoneda C v))).obj u) :
      NatTrans (F.obj u) (F.obj v) :=
    NatTrans.comp α (realYonedaFwd F v)
  let bwd (u : C.Obj) (β : NatTrans (F.obj u) (F.obj v)) :
      (nerve F (real F (yoneda C v))).obj u :=
    NatTrans.comp β (realYonedaBwd F v)
  have hleft : ∀ u α, bwd u (fwd u α) = α := fun u α =>
    natTrans_ext fun d s => realYoneda_left F v d (α.app d s)
  have hright : ∀ u β, fwd u (bwd u β) = β := fun u β =>
    natTrans_ext fun d s => realYoneda_right F v d (β.app d s)
  have hcomp : ∀ u : C.Obj,
      (fwd u) ∘ ((realUnit F (yoneda C v)).app u) = F.map (X := u) (Y := v) := fun u =>
    funext fun f => natTrans_ext fun d s => rfl
  constructor
  · constructor
    · intro h u
      have heq := (bijective_comp_equiv_iff
        ((realUnit F (yoneda C v)).app u) (fwd u) (bwd u) (hleft u) (hright u)).1
      rw [← hcomp u]
      exact heq.mp (h u)
    · intro h u
      have heq := (bijective_comp_equiv_iff
        ((realUnit F (yoneda C v)).app u) (fwd u) (bwd u) (hleft u) (hright u)).1
      exact heq.mpr (by rw [hcomp u]; exact h u)
  · constructor
    · intro h u
      have heq := (bijective_comp_equiv_iff
        ((realUnit F (yoneda C v)).app u) (fwd u) (bwd u) (hleft u) (hright u)).2
      rw [← hcomp u]
      exact heq.mp (h u)
    · intro h u
      have heq := (bijective_comp_equiv_iff
        ((realUnit F (yoneda C v)).app u) (fwd u) (bwd u) (hleft u) (hright u)).2
      exact heq.mpr (by rw [hcomp u]; exact h u)

private lemma yonedaMap_bijective {D : SmallCat} (A B : D.Obj) :
    Function.Bijective (yonedaMap D (u := A) (v := B)) := by
  let inv (α : NatTrans (yoneda D A) (yoneda D B)) : D.Hom A B := α.app A (D.id A)
  have hleft : ∀ f : D.Hom A B, inv (yonedaMap D f) = f := fun f => D.id_comp f
  have hright : ∀ α : NatTrans (yoneda D A) (yoneda D B), yonedaMap D (inv α) = α := fun α =>
    natTrans_ext fun d g => by
      change (yoneda D B).map g (α.app A (D.id A)) = α.app d g
      rw [α.naturality g (D.id A)]
      change α.app d (D.comp g (D.id A)) = α.app d g
      rw [D.comp_id g]
  exact ⟨fun f1 f2 h => by have := congrArg inv h; rw [hleft, hleft] at this; exact this,
         fun α => ⟨inv α, hright α⟩⟩

private lemma stage0_empty_iff {C0 D : SmallCat} (F0 : CatFunctor C0 D) :
    ¬ Nonempty (CarrOb (towerFunc F0 0)) ↔ F0.FullyFaithful := by
  constructor
  · intro hempty X Y
    have hnotfail : ¬ IsFailureLocus (PshFunctor.ofFunctor F0) Y := fun hfail =>
      hempty ⟨⟨(Y, false), hfail⟩⟩
    have hiso : (realUnit (PshFunctor.ofFunctor F0) (yoneda C0 Y)).IsIso :=
      Classical.byContradiction hnotfail
    have hbij_psh : Function.Bijective ((PshFunctor.ofFunctor F0).map (X := X) (Y := Y)) :=
      (realUnit_yoneda_char (PshFunctor.ofFunctor F0) Y).2.mp hiso X
    have hy := yonedaMap_bijective (D := D) (F0.obj X) (F0.obj Y)
    have hcomp : (yonedaMap D (u := F0.obj X) (v := F0.obj Y)) ∘ (F0.map (X := X) (Y := Y)) =
        (PshFunctor.ofFunctor F0).map (X := X) (Y := Y) := rfl
    constructor
    · intro f1 f2 h
      exact hbij_psh.1 (by change yonedaMap D (F0.map f1) = yonedaMap D (F0.map f2); rw [h])
    · intro g
      obtain ⟨f, hf⟩ := hbij_psh.2 (yonedaMap D g)
      exact ⟨f, hy.1 hf⟩
  · intro hff ⟨⟨(v, _), hfail⟩⟩
    apply hfail
    change (realUnit (PshFunctor.ofFunctor F0) (yoneda C0 v)).IsIso
    rw [(realUnit_yoneda_char (PshFunctor.ofFunctor F0) v).2]
    intro u
    have hy := yonedaMap_bijective (D := D) (F0.obj u) (F0.obj v)
    have hcomp : (PshFunctor.ofFunctor F0).map (X := u) (Y := v) =
        (yonedaMap D (u := F0.obj u) (v := F0.obj v)) ∘ (F0.map (X := u) (Y := v)) := rfl
    rw [hcomp]
    exact Function.Bijective.comp hy (hff (X := u) (Y := v))

private lemma extendFunctor_not_faithful_of_nonempty {C D : SmallCat} (F : PshFunctor C D)
    (hne : Nonempty (CarrOb F)) : ¬ (extendFunctor F).Faithful := by
  intro hF1
  have hF : F.Faithful := by
    intro X Y f g hfg
    apply promote_faithful F
    apply hF1
    apply natTrans_ext
    intro d s
    have h := congrFun (congrFun (extendFunctor_compat F f) d) s
    have h' := congrFun (congrFun (extendFunctor_compat F g) d) s
    rw [h, h', hfg]
  rcases hne with ⟨⟨⟨v, _⟩, hv⟩⟩
  have hmonic : (realUnit F (yoneda C v)).IsMonic :=
    (realUnit_yoneda_char F v).1.mpr (fun u => hF (X := u) (Y := v))
  let qOb : CarrOb F := ⟨(v, true), hv⟩
  let kOb : CarrOb F := ⟨(v, false), hv⟩
  let ι : (CarrCat F).Hom qOb kOb :=
    { app := fun u =>
        Quot.lift
          (fun f => ⟨(f, f), rfl⟩)
          (fun f1 f2 h => by
            have heq : f1 = f2 := hmonic u h
            subst heq
            rfl)
      naturality := fun _ => Quot.ind (fun _ => rfl) }
  let loop : (FreeExtCat F).Hom (Sum.inl v) (Sum.inl v) :=
    Quot.mk _ (.cons (.anchorQ v hv) (.cons (.ofCarr ι) (.cons (.anchorK v hv) (.nil _))))
  have hne_loop : loop ≠ (FreeExtCat F).id (Sum.inl v) := by
    intro heq
    have hanc := congrArg (fun h => nfAnchors (toNF h)) heq
    change 2 = 0 at hanc
    exact Nat.succ_ne_zero 1 hanc
  have hmap_eq : (extendFunctor F).map loop = (extendFunctor F).map ((FreeExtCat F).id (Sum.inl v)) := by
    apply natTrans_ext
    intro d s
    dsimp only [loop, extendFunctor, extendPath, extendGen, FreeExtCat, NatTrans.comp, NatTrans.id,
      realMap, realYonedaFwd, realYonedaBwd, kernelProj1, imageQuot, ι, qOb, kOb]
    rw [F.map_id v]
    rfl
  exact hne_loop (hF1 hmap_eq)

private lemma nonempty_carrOb_of_not_faithful {C D : SmallCat} (F : PshFunctor C D)
    (hnf : ¬ F.Faithful) : Nonempty (CarrOb F) := by
  by_contra hempty
  apply hnf
  intro X Y
  have hnotfail : ¬ IsFailureLocus F Y := fun hfail => hempty ⟨⟨(Y, false), hfail⟩⟩
  have hiso : (realUnit F (yoneda C Y)).IsIso := Classical.byContradiction hnotfail
  exact ((realUnit_yoneda_char F Y).2.mp hiso X).1

private lemma tower_stabilization {C0 D : SmallCat} (F0 : CatFunctor C0 D) :
    (¬ Nonempty (CarrOb (towerFunc F0 0)) ↔ F0.FullyFaithful) ∧
    (¬ F0.FullyFaithful →
      ¬ (towerFunc F0 1).Faithful ∧ ∀ n : Nat, Nonempty (CarrOb (towerFunc F0 n))) ∧
    ((∃ n : Nat, ¬ Nonempty (CarrOb (towerFunc F0 n))) ↔ F0.FullyFaithful) := by
  have h0 := stage0_empty_iff F0
  have hneg : ¬ F0.FullyFaithful →
      ¬ (towerFunc F0 1).Faithful ∧ ∀ n : Nat, Nonempty (CarrOb (towerFunc F0 n)) := by
    intro hnotff
    have hne0 : Nonempty (CarrOb (towerFunc F0 0)) :=
      Classical.byContradiction fun h => hnotff (h0.mp h)
    have hnf_succ : ∀ n : Nat, ¬ (towerFunc F0 (n + 1)).Faithful := by
      intro n
      induction n with
      | zero => exact extendFunctor_not_faithful_of_nonempty (towerFunc F0 0) hne0
      | succ n ih =>
          exact extendFunctor_not_faithful_of_nonempty (towerFunc F0 (n + 1))
            (nonempty_carrOb_of_not_faithful (towerFunc F0 (n + 1)) ih)
    refine ⟨hnf_succ 0, fun n => ?_⟩
    cases n with
    | zero => exact hne0
    | succ n => exact nonempty_carrOb_of_not_faithful (towerFunc F0 (n + 1)) (hnf_succ n)
  refine ⟨h0, hneg, ?_⟩
  constructor
  · rintro ⟨n, hempty⟩
    by_contra hnotff
    exact hempty ((hneg hnotff).2 n)
  · intro hff
    exact ⟨0, h0.mpr hff⟩

/-! ### Section 4: Part 4 (Q3 — Complete Lan-Faithfulness Frontier) -/

private lemma lanUnit_iso_of_fullyFaithful {C D : SmallCat} (F : CatFunctor C D)
    (hff : F.FullyFaithful) (X : Presheaf C) : (lanUnit F X).IsIso := by
  intro c0
  let preimg {c : C.Obj} (g : D.Hom (F.obj c0) (F.obj c)) : C.Hom c0 c :=
    Classical.choose ((hff (X := c0) (Y := c)).2 g)
  have hpreimg : ∀ {c : C.Obj} (g : D.Hom (F.obj c0) (F.obj c)), F.map (preimg g) = g :=
    fun g => Classical.choose_spec ((hff (X := c0) (Y := _)).2 g)
  have hpreimg_unique : ∀ {c : C.Obj} (f : C.Hom c0 c) (g : D.Hom (F.obj c0) (F.obj c)),
      F.map f = g → preimg g = f := fun f g hf =>
    (hff (X := c0) (Y := _)).1 (Eq.trans (hpreimg g) hf.symm)
  let inv : (lan F X).obj (F.obj c0) → X.obj c0 :=
    Quot.lift
      (fun p => X.map (preimg p.2.1) p.2.2)
      (fun _ _ r => by
        cases r with
        | step f g x =>
            change X.map (preimg (D.comp g (F.map f))) x = X.map (preimg g) (X.map f x)
            have heq : preimg (D.comp g (F.map f)) = C.comp (preimg g) f := by
              apply hpreimg_unique
              rw [F.map_comp, hpreimg]
            rw [heq, X.map_comp])
  have hleft : ∀ x : X.obj c0, inv ((lanUnit F X).app c0 x) = x := fun x => by
    change X.map (preimg (D.id (F.obj c0))) x = x
    have hid : preimg (D.id (F.obj c0)) = C.id c0 := hpreimg_unique (C.id c0) _ (F.map_id c0)
    rw [hid, X.map_id]
  have hright : ∀ q : (lan F X).obj (F.obj c0), (lanUnit F X).app c0 (inv q) = q :=
    Quot.ind fun ⟨c, g, x⟩ => by
      change Quot.mk (LanRel F X (F.obj c0)) ⟨c0, D.id (F.obj c0), X.map (preimg g) x⟩ =
        Quot.mk (LanRel F X (F.obj c0)) ⟨c, g, x⟩
      have hstep : Quot.mk (LanRel F X (F.obj c0)) ⟨c, D.comp (D.id (F.obj c0)) (F.map (preimg g)), x⟩ =
          Quot.mk (LanRel F X (F.obj c0)) ⟨c0, D.id (F.obj c0), X.map (preimg g) x⟩ :=
        Quot.sound (LanRel.step (preimg g) (D.id (F.obj c0)) x)
      rw [← hstep, D.id_comp, hpreimg]
  exact ⟨fun x1 x2 h => by have := congrArg inv h; rw [hleft, hleft] at this; exact this,
         fun q => ⟨inv q, hright q⟩⟩

private lemma faithful_of_lanUnit_monic {C D : SmallCat} (F : CatFunctor C D)
    (hmonic : ∀ X : Presheaf C, (lanUnit F X).IsMonic) : F.Faithful := by
  intro u v
  exact (lanUnit_yoneda_char F v).1.mp (hmonic (yoneda C v)) u

private lemma bicyclic_counterexample :
    bicyclicIncl.Faithful ∧ ¬ (lanUnit bicyclicIncl bicyclicTorsionPsh).IsMonic := by
  constructor
  · intro _ _ (k1 : Nat) (k2 : Nat) h
    have h0 := congrFun h 0
    change 0 + k1 = 0 + k2 at h0
    rw [Nat.zero_add, Nat.zero_add] at h0
    exact h0
  · intro hmonic
    let pred : EndNatCat.Hom () () := Nat.pred
    have hba : EndNatCat.comp pred (bicyclicIncl.map (X := ()) (Y := ()) (1 : Nat)) = EndNatCat.id () :=
      funext fun n => Nat.pred_succ n
    let x0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
    let x1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
    have h0 : (lanUnit bicyclicIncl bicyclicTorsionPsh).app () x0 =
        Quot.mk (LanRel bicyclicIncl bicyclicTorsionPsh ()) ⟨(), pred, ⟨2, Nat.lt_succ_self 2⟩⟩ := by
      change Quot.mk (LanRel bicyclicIncl bicyclicTorsionPsh ()) ⟨(), EndNatCat.id (), x0⟩ =
        Quot.mk (LanRel bicyclicIncl bicyclicTorsionPsh ()) ⟨(), pred, ⟨2, Nat.lt_succ_self 2⟩⟩
      rw [← hba]
      exact Quot.sound (LanRel.step (F := bicyclicIncl) (X := bicyclicTorsionPsh) (1 : Nat) pred x0)
    have h1 : (lanUnit bicyclicIncl bicyclicTorsionPsh).app () x1 =
        Quot.mk (LanRel bicyclicIncl bicyclicTorsionPsh ()) ⟨(), pred, ⟨2, Nat.lt_succ_self 2⟩⟩ := by
      change Quot.mk (LanRel bicyclicIncl bicyclicTorsionPsh ()) ⟨(), EndNatCat.id (), x1⟩ =
        Quot.mk (LanRel bicyclicIncl bicyclicTorsionPsh ()) ⟨(), pred, ⟨2, Nat.lt_succ_self 2⟩⟩
      rw [← hba]
      exact Quot.sound (LanRel.step (F := bicyclicIncl) (X := bicyclicTorsionPsh) (1 : Nat) pred x1)
    have heq : x0 = x1 := hmonic () (Eq.trans h0 h1.symm)
    have hval := congrArg Fin.val heq
    exact Nat.zero_ne_one hval

private lemma crown_counterexample :
    crownToTerm.Faithful ∧ crownMobiusPsh.IsTorsionFree ∧
    (∀ {X Y : CrownCat.Obj} (f : CrownCat.Hom X Y),
      Function.Bijective (crownMobiusPsh.map f)) ∧
    ¬ (lanUnit crownToTerm crownMobiusPsh).IsMonic := by
  have hbij : ∀ {X Y : CrownCat.Obj} (f : CrownCat.Hom X Y),
      Function.Bijective (crownMobiusPsh.map f) := by
    intro X Y f
    cases f with
    | id _ => exact ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩
    | f0 => exact ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩
    | g0 => exact ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩
    | f1 => exact ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩
    | g1 =>
        exact ⟨fun b1 b2 h => by cases b1 <;> cases b2 <;> simp [crownMobiusPsh] at h ⊢,
               fun b => ⟨!b, by cases b <;> rfl⟩⟩
  refine ⟨?_, fun f => (hbij f).1, hbij, ?_⟩
  · intro X Y f g _
    cases f <;> cases g <;> rfl
  · intro hmonic
    have hf0 : Quot.mk (LanRel crownToTerm crownMobiusPsh ()) ⟨.a0, (), false⟩ =
        Quot.mk (LanRel crownToTerm crownMobiusPsh ()) ⟨.b0, (), false⟩ :=
      Quot.sound (LanRel.step (F := crownToTerm) (X := crownMobiusPsh) CrownHom.f0 () false)
    have hg0 : Quot.mk (LanRel crownToTerm crownMobiusPsh ()) ⟨.a1, (), false⟩ =
        Quot.mk (LanRel crownToTerm crownMobiusPsh ()) ⟨.b0, (), false⟩ :=
      Quot.sound (LanRel.step (F := crownToTerm) (X := crownMobiusPsh) CrownHom.g0 () false)
    have hf1 : Quot.mk (LanRel crownToTerm crownMobiusPsh ()) ⟨.a0, (), false⟩ =
        Quot.mk (LanRel crownToTerm crownMobiusPsh ()) ⟨.b1, (), false⟩ :=
      Quot.sound (LanRel.step (F := crownToTerm) (X := crownMobiusPsh) CrownHom.f1 () false)
    have hg1 : Quot.mk (LanRel crownToTerm crownMobiusPsh ()) ⟨.a1, (), true⟩ =
        Quot.mk (LanRel crownToTerm crownMobiusPsh ()) ⟨.b1, (), false⟩ :=
      Quot.sound (LanRel.step (F := crownToTerm) (X := crownMobiusPsh) CrownHom.g1 () true)
    have hcollapse : (lanUnit crownToTerm crownMobiusPsh).app .a1 false =
        (lanUnit crownToTerm crownMobiusPsh).app .a1 true :=
      Eq.trans hg0 (Eq.trans hf0.symm (Eq.trans hf1 hg1.symm))
    have hft : false = true := hmonic .a1 hcollapse
    exact Bool.false_ne_true hft

/-! ### Main Theorem Assembly -/

theorem main :
    (∀ (C D : SmallCat) (F : CatFunctor C D),
      (∀ (X : Presheaf C) (Y : Presheaf D),
        (∀ α : NatTrans (lan F X) Y, lanAdjBackward F X Y (lanAdjForward F X Y α) = α) ∧
        (∀ β : NatTrans X (precomp F Y), lanAdjForward F X Y (lanAdjBackward F X Y β) = β)) ∧
      (∀ v : C.Obj,
        ((lanUnit F (yoneda C v)).IsMonic ↔
          ∀ u : C.Obj, Function.Injective (F.map (X := u) (Y := v))) ∧
        ((lanUnit F (yoneda C v)).IsIso ↔
          ∀ u : C.Obj, Function.Bijective (F.map (X := u) (Y := v))))) ∧
    (∀ (C D : SmallCat) (F : PshFunctor C D),
      (promote F).Faithful ∧
      (∀ (X Y : C.Obj) (f : C.Hom X Y),
        (∃ g : (FreeExtCat F).Hom (Sum.inl Y) (Sum.inl X),
          (FreeExtCat F).comp ((promote F).map f) g = (FreeExtCat F).id (Sum.inl X) ∧
          (FreeExtCat F).comp g ((promote F).map f) = (FreeExtCat F).id (Sum.inl Y)) →
        ∃ g : C.Hom Y X, C.comp f g = C.id X ∧ C.comp g f = C.id Y) ∧
      (∀ X Y : C.Obj,
        Nonempty ((FreeExtCat F).Hom (Sum.inl X) (Sum.inl Y)) ↔ Nonempty (C.Hom X Y)) ∧
      (∀ X : C.Obj, (extendFunctor F).obj (Sum.inl X) = F.obj X) ∧
      (∀ {X Y : C.Obj} (f : C.Hom X Y),
        ((extendFunctor F).map ((promote F).map f)).app = (F.map f).app)) ∧
    (∀ (C0 D : SmallCat) (F0 : CatFunctor C0 D),
      (¬ Nonempty (CarrOb (towerFunc F0 0)) ↔ F0.FullyFaithful) ∧
      (¬ F0.FullyFaithful →
        ¬ (towerFunc F0 1).Faithful ∧ ∀ n : Nat, Nonempty (CarrOb (towerFunc F0 n))) ∧
      ((∃ n : Nat, ¬ Nonempty (CarrOb (towerFunc F0 n))) ↔ F0.FullyFaithful)) ∧
    ((∀ (C D : SmallCat) (F : CatFunctor C D),
        (F.FullyFaithful → ∀ X : Presheaf C, (lanUnit F X).IsIso) ∧
        ((∀ X : Presheaf C, (lanUnit F X).IsMonic) → F.Faithful)) ∧
      (bicyclicIncl.Faithful ∧ ¬ (lanUnit bicyclicIncl bicyclicTorsionPsh).IsMonic) ∧
      (crownToTerm.Faithful ∧ crownMobiusPsh.IsTorsionFree ∧
        (∀ {X Y : CrownCat.Obj} (f : CrownCat.Hom X Y),
          Function.Bijective (crownMobiusPsh.map f)) ∧
        ¬ (lanUnit crownToTerm crownMobiusPsh).IsMonic)) :=
  ⟨fun _ _ F => ⟨fun X Y => ⟨lan_adj_left F X Y, lan_adj_right F X Y⟩, lanUnit_yoneda_char F⟩,
   fun _ _ F => ⟨@promote_faithful _ _ F, promote_reflects_iso F, edge_locality F,
     fun _ => rfl, fun f => extendFunctor_compat F f⟩,
   fun _ _ F0 => tower_stabilization F0,
   ⟨fun _ _ F => ⟨lanUnit_iso_of_fullyFaithful F, faithful_of_lanUnit_monic F⟩,
    bicyclic_counterexample, crown_counterexample⟩⟩

end OMA.P_mo_511568

theorem OMA.solution : type_of% @OMA.S_mo_511568.main := OMA.P_mo_511568.main
