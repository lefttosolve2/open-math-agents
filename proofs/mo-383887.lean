import OMAStatements.S_mo_383887
import Mathlib

open OMA.S_mo_383887

namespace OMA.P_mo_383887

variable {Y X T : BDL}

theorem bot_inf (L : BDL) (a : L.Carrier) : L.inf L.bot a = L.bot := by
  rw [L.inf_comm, L.inf_bot]

theorem bot_sup (L : BDL) (a : L.Carrier) : L.sup L.bot a = a := by
  rw [L.sup_comm, L.sup_bot]

def a (f : BDLHom Y X) (x : X.Carrier) : (gluedFrame f).Carrier :=
  ⟨(x,Y.bot), by change X.inf (f.toFun Y.bot) x = _; rw [f.map_bot, bot_inf]⟩

def b (f : BDLHom Y X) (y : Y.Carrier) : (gluedFrame f).Carrier :=
  ⟨(f.toFun y,y), X.inf_idem _⟩

theorem a_bot (f : BDLHom Y X) : a f X.bot = (gluedFrame f).bot := rfl
theorem b_bot (f : BDLHom Y X) : b f Y.bot = (gluedFrame f).bot :=
  Subtype.ext (Prod.ext f.map_bot rfl)
theorem b_top (f : BDLHom Y X) : b f Y.top = (gluedFrame f).top :=
  Subtype.ext (Prod.ext f.map_top rfl)
theorem a_inf (f : BDLHom Y X) (x z : X.Carrier) :
    a f (X.inf x z) = (gluedFrame f).inf (a f x) (a f z) :=
  Subtype.ext (Prod.ext rfl (Y.inf_idem _).symm)
theorem a_sup (f : BDLHom Y X) (x z : X.Carrier) :
    a f (X.sup x z) = (gluedFrame f).sup (a f x) (a f z) :=
  Subtype.ext (Prod.ext rfl (Y.sup_idem _).symm)
theorem b_inf (f : BDLHom Y X) (y z : Y.Carrier) :
    b f (Y.inf y z) = (gluedFrame f).inf (b f y) (b f z) :=
  Subtype.ext (Prod.ext (f.map_inf _ _) rfl)
theorem b_sup (f : BDLHom Y X) (y z : Y.Carrier) :
    b f (Y.sup y z) = (gluedFrame f).sup (b f y) (b f z) :=
  Subtype.ext (Prod.ext (f.map_sup _ _) rfl)
theorem compat_eq (f : BDLHom Y X) (y : Y.Carrier) :
    (gluedFrame f).inf (b f y) (a f X.top) = a f (f.toFun y) :=
  Subtype.ext (Prod.ext (X.inf_top _) (Y.inf_bot _))
theorem sup_eq (L : BDL) {x y : L.Carrier} (h : L.inf x y = x) :
    L.sup y x = y := by
  rw [← h, L.inf_comm x y, L.sup_inf_self]
theorem decomp (f : BDLHom Y X) (p : (gluedFrame f).Carrier) :
    (gluedFrame f).sup (a f p.val.1) (b f p.val.2) = p :=
  Subtype.ext (Prod.ext (sup_eq X p.property) (bot_sup Y _))

def dataOf (f : BDLHom Y X) (p : BDLHom (gluedFrame f) T) : GluedPointData f T where
  openSub := p.toFun (a f X.top)
  yPoint :=
    { toFun := fun y => p.toFun (b f y)
      map_bot := by rw [b_bot, p.map_bot]
      map_top := by rw [b_top, p.map_top]
      map_inf := by intro y z; rw [b_inf, p.map_inf]
      map_sup := by intro y z; rw [b_sup, p.map_sup] }
  xRel := fun x => p.toFun (a f x)
  xRel_bot := by rw [a_bot, p.map_bot]
  xRel_top := rfl
  xRel_inf := by intro x z; rw [a_inf, p.map_inf]
  xRel_sup := by intro x z; rw [a_sup, p.map_sup]
  compat := by intro y; rw [← p.map_inf, compat_eq]

theorem rel_le {f : BDLHom Y X} (d : GluedPointData f T) (x : X.Carrier) :
    T.inf (d.xRel x) d.openSub = d.xRel x := by
  rw [← d.xRel_top, ← d.xRel_inf, X.inf_top]

theorem cross {f : BDLHom Y X} (d : GluedPointData f T)
    (x z : X.Carrier) (y : Y.Carrier) (h : bdlLe X (f.toFun y) z) :
    T.sup (T.inf (d.xRel x) (d.xRel z)) (T.inf (d.xRel x) (d.yPoint.toFun y)) =
      T.inf (d.xRel x) (d.xRel z) := by
  have e : T.inf (d.xRel x) (d.yPoint.toFun y) =
      T.inf (d.xRel x) (d.xRel (f.toFun y)) := by
    rw [← d.compat, T.inf_comm (d.yPoint.toFun y), ← T.inf_assoc, rel_le]
  rw [e, ← T.inf_sup_left, ← d.xRel_sup, sup_eq X h]

theorem distrib (L : BDL) (w x y z : L.Carrier) :
    L.inf (L.sup w x) (L.sup y z) =
      L.sup (L.sup (L.inf w y) (L.inf w z)) (L.sup (L.inf x y) (L.inf x z)) := by
  rw [L.inf_comm, L.inf_sup_left]
  congr 1 <;> rw [L.inf_comm, L.inf_sup_left]

def homOf {f : BDLHom Y X} (d : GluedPointData f T) : BDLHom (gluedFrame f) T where
  toFun p := T.sup (d.xRel p.val.1) (d.yPoint.toFun p.val.2)
  map_bot := by change T.sup (d.xRel X.bot) (d.yPoint.toFun Y.bot) = _; rw [d.xRel_bot, d.yPoint.map_bot, T.sup_bot]
  map_top := by change T.sup (d.xRel X.top) (d.yPoint.toFun Y.top) = _; rw [d.yPoint.map_top, T.sup_top]
  map_sup := by
    intro p q
    change T.sup (d.xRel (X.sup p.val.1 q.val.1)) (d.yPoint.toFun (Y.sup p.val.2 q.val.2)) = _
    rw [d.xRel_sup, d.yPoint.map_sup]
    simp only [T.sup_assoc]
    rw [← T.sup_assoc (d.xRel q.val.1), T.sup_comm (d.xRel q.val.1) (d.yPoint.toFun p.val.2), T.sup_assoc]
  map_inf := by
    intro p q
    change T.sup (d.xRel (X.inf p.val.1 q.val.1)) (d.yPoint.toFun (Y.inf p.val.2 q.val.2)) = _
    rw [d.xRel_inf, d.yPoint.map_inf, distrib, cross d _ _ _ q.property, ← T.sup_assoc]
    rw [T.inf_comm (d.yPoint.toFun p.val.2) (d.xRel q.val.1), T.inf_comm (d.xRel p.val.1) (d.xRel q.val.1), cross d _ _ _ p.property]

theorem hom_ext {A B : BDL} {p q : BDLHom A B} (h : p.toFun = q.toFun) : p = q := by
  cases p; cases q; cases h; rfl

theorem data_ext {f : BDLHom Y X} {p q : GluedPointData f T}
    (h₁ : p.openSub = q.openSub) (h₂ : p.yPoint = q.yPoint) (h₃ : p.xRel = q.xRel) : p = q := by
  cases p; cases q; cases h₁; cases h₂; cases h₃; rfl

def equivData (f : BDLHom Y X) (T : BDL) :
    Equiv (BDLHom (gluedFrame f) T) (GluedPointData f T) where
  toFun := dataOf f
  invFun := homOf
  left_inv p := by
    apply hom_ext
    funext x
    change T.sup (p.toFun (a f x.val.1)) (p.toFun (b f x.val.2)) = _
    rw [← p.map_sup, decomp]
  right_inv d := by
    apply data_ext
    · change T.sup (d.xRel X.top) (d.yPoint.toFun Y.bot) = _
      rw [d.yPoint.map_bot, T.sup_bot, d.xRel_top]
    · apply hom_ext
      funext y
      change T.sup (d.xRel (f.toFun y)) (d.yPoint.toFun y) = _
      rw [← d.compat, T.sup_comm, T.sup_inf_self]
    · funext x
      change T.sup (d.xRel x) (d.yPoint.toFun Y.bot) = _
      rw [d.yPoint.map_bot, T.sup_bot]

def xPoint (f : BDLHom Y X) (p : BDLHom X boolBDL) : BDLHom (gluedFrame f) boolBDL where
  toFun z := p.toFun z.val.1
  map_bot := p.map_bot
  map_top := p.map_top
  map_inf _ _ := p.map_inf _ _
  map_sup _ _ := p.map_sup _ _

def yPoint (f : BDLHom Y X) (p : BDLHom Y boolBDL) : BDLHom (gluedFrame f) boolBDL where
  toFun z := p.toFun z.val.2
  map_bot := p.map_bot
  map_top := p.map_top
  map_inf _ _ := p.map_inf _ _
  map_sup _ _ := p.map_sup _ _

theorem classicalEquiv (f : BDLHom Y X) :
    Nonempty (Equiv (BDLHom (gluedFrame f) boolBDL) (BDLHom X boolBDL ⊕ BDLHom Y boolBDL)) := by
  classical
  let F : BDLHom X boolBDL ⊕ BDLHom Y boolBDL → BDLHom (gluedFrame f) boolBDL :=
    fun s => s.elim (xPoint f) (yPoint f)
  refine ⟨(Equiv.ofBijective F ⟨?_, ?_⟩).symm⟩
  · intro s t h
    cases s with
    | inl p =>
      cases t with
      | inl q =>
        congr
        apply hom_ext
        funext x
        exact congrArg (fun r => r.toFun (a f x)) h
      | inr q =>
        have e : p.toFun X.top = q.toFun Y.bot := congrArg (fun r => r.toFun (a f X.top)) h
        rw [p.map_top,q.map_bot] at e
        cases e
    | inr p =>
      cases t with
      | inl q =>
        have e : p.toFun Y.bot = q.toFun X.top := congrArg (fun r => r.toFun (a f X.top)) h
        rw [p.map_bot,q.map_top] at e
        cases e
      | inr q =>
        congr
        apply hom_ext
        funext y
        exact congrArg (fun r => r.toFun (b f y)) h
  · intro p
    let d := dataOf f p
    cases h : (d.openSub : Bool)
    · refine ⟨Sum.inr d.yPoint, ?_⟩
      apply hom_ext
      funext z
      have e := congrArg (fun r => r.toFun z) ((equivData f boolBDL).left_inv p)
      change boolBDL.sup (d.xRel z.val.1) (d.yPoint.toFun z.val.2) = p.toFun z at e
      have h' := rel_le d z.val.1
      rw [h] at h'
      change boolBDL.inf (d.xRel z.val.1) boolBDL.bot = _ at h'
      rw [boolBDL.inf_bot] at h'
      change d.yPoint.toFun z.val.2 = _
      rwa [← h', bot_sup] at e
    · let r : BDLHom X boolBDL := ⟨d.xRel,d.xRel_bot, d.xRel_top.trans h,d.xRel_inf,d.xRel_sup⟩
      refine ⟨Sum.inl r, ?_⟩
      apply hom_ext
      funext z
      have e := congrArg (fun r => r.toFun z) ((equivData f boolBDL).left_inv p)
      change boolBDL.sup (d.xRel z.val.1) (d.yPoint.toFun z.val.2) = p.toFun z at e
      have c := d.compat z.val.2
      rw [h] at c
      change boolBDL.inf (d.yPoint.toFun z.val.2) boolBDL.top = _ at c
      rw [boolBDL.inf_top] at c
      have hz := sup_eq boolBDL (show boolBDL.inf (d.xRel (f.toFun z.val.2)) (d.xRel z.val.1) = _ from
        (d.xRel_inf _ _).symm.trans (congrArg d.xRel z.property))
      change boolBDL.sup (d.xRel z.val.1) (d.xRel (f.toFun z.val.2)) = _ at hz
      change d.xRel z.val.1 = _
      rwa [c, hz] at e

end OMA.P_mo_383887

open OMA.P_mo_383887

theorem OMA.solution : type_of% @OMA.S_mo_383887.main := by
  refine ⟨fun f T => ⟨equivData f T⟩, fun f => classicalEquiv f, ?_⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro h
    have e := congrArg (fun p => p.val.1) h
    cases e
  · intro h
    have e := congrArg (fun p => p.val.2) h
    cases e
  · intro h
    have e := congrArg (fun p => p.val.1) h
    cases e
  · refine ⟨xPoint (bdlId boolBDL) (bdlId boolBDL), yPoint (bdlId boolBDL) (bdlId boolBDL), ?_⟩
    intro h
    have e := congrArg (fun p => p.toFun (gluedOpenElem (bdlId boolBDL))) h
    cases e
  · refine ⟨dataOf (bdlId boolBDL) (bdlId sierpBDL), ?_, ?_⟩
    · intro h
      have e := congrArg (fun p => p.val.1) h
      cases e
    · intro h
      have e := congrArg (fun p => p.val.2) h
      cases e
