import OMAStatements.S_mo_471905
import Mathlib

-- Problem: mo-471905
-- Upstream: https://mathoverflow.net/questions/471905
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_471905

open OMA.S_mo_471905

universe u v
variable {J : Type v} {D : J → Type u} {G H : SmoothGroupoid D}

theorem regular_ext {X Y : Presentation G} (a b : RegularMap X Y)
    (hb : a.base = b.base) (hl : a.label = b.label) : a = b := by
  cases a
  cases b
  cases hb
  cases hl
  rfl

theorem mul_unit_left {g : G.Arr.Pt} {x : G.Obj.Pt} (h : G.tgt g = x)
    (e : G.src (G.unit x) = G.tgt g) :
    G.mul (G.unit x) g e = g := by
  subst x
  exact G.unit_mul g

theorem eval_over (X : Presentation G) (x : X.base.Pt) :
    (evaluate X x).comp (overAtlas X) = overAtlas (atPoint (X.obj x)) := by
  apply regular_ext
  · rfl
  · funext z
    change G.mul (G.unit (X.obj x)) (G.unit (X.obj x)) _ = G.unit (X.obj x)
    exact mul_unit_left (G.tgt_unit _) _

theorem eval_univ (g : G.Arr.Pt) :
    (evaluate (source G) g).comp (universal G) =
      (pointArrow g rfl rfl).comp (evaluate (target G) g) := by
  apply regular_ext
  · rfl
  · funext z
    change G.mul g (G.unit (G.src g)) _ = G.mul (G.unit (G.tgt g)) g _
    rw [G.mul_unit, G.unit_mul]

theorem point_comp {x y z : G.Obj.Pt} (h g : G.Arr.Pt)
    (hs : G.src h = x) (ht : G.tgt h = y)
    (gs : G.src g = y) (gt : G.tgt g = z) :
    (pointArrow h hs ht).comp (pointArrow g gs gt) =
      pointArrow (G.mul g h (gs.trans ht.symm))
        ((G.src_mul _ _ _).trans hs) ((G.tgt_mul _ _ _).trans gt) := by
  apply regular_ext <;> rfl

theorem point_unit (x : G.Obj.Pt) :
    pointArrow (G.unit x) (G.src_unit x) (G.tgt_unit x) =
      RegularMap.id (atPoint x) := by
  apply regular_ext <;> rfl

def leftAct (F : StackMap G H) (g : G.Arr.Pt)
    (p : (atlasBundle F).total.Pt) (e : (atlasBundle F).proj p = G.src g) :
    (atlasBundle F).total.Pt :=
  (F.map (overAtlas (target G))).hom
    ((F.map (universal G)).hom
      ((F.map (overAtlas (source G))).lift g p e))

theorem left_smooth (F : StackMap G H) :
    ∀ j g p (e : ∀ z, (atlasBundle F).proj (p z) = G.src (g z)),
      G.Arr.plot j g → (atlasBundle F).total.plot j p →
      (atlasBundle F).total.plot j (fun z => leftAct F (g z) (p z) (e z)) := by
  intro j g p e hg hp
  exact (F.map (overAtlas (target G))).smooth j _
    ((F.map (universal G)).smooth j _
      ((F.map (overAtlas (source G))).lift_smooth j g p e hg hp))

theorem lift_unique {X Y : Presentation G} {a : RegularMap X Y}
    {P : RightBundle H X.base} {Q : RightBundle H Y.base}
    (f : ImageMap a P Q) (x : X.base.Pt) (q : Q.total.Pt)
    (e : Q.proj q = a.base x) (p : P.total.Pt)
    (hx : P.proj p = x) (hq : f.hom p = q) :
    f.lift x q e = p := by
  subst x
  subst q
  exact f.lift_hom p

theorem left_induced (F : StackMap G H) (g : G.Arr.Pt)
    (p : (atlasBundle F).total.Pt) (e : (atlasBundle F).proj p = G.src g) :
    leftAct F g p e = pointTransport F g rfl rfl p e := by
  let a := F.map (overAtlas (source G))
  let b := F.map (overAtlas (target G))
  let c := F.map (universal G)
  let ap := F.map (overAtlas (atPoint (G.src g)))
  let bp := F.map (overAtlas (atPoint (G.tgt g)))
  let ep := F.map (evaluate (source G) g)
  let fp := F.map (evaluate (target G) g)
  let q := ap.lift PUnit.unit p e
  have hq : a.hom (ep.hom q) = p := by
    change (F.map (overAtlas (source G))).hom
      ((F.map (evaluate (source G) g)).hom q) = p
    rw [← F.map_comp, eval_over]
    exact ap.hom_lift _ _ _
  have hpr : (F.obj (source G)).proj (ep.hom q) = g :=
    ep.covers q
  have hLift : a.lift g p e = ep.hom q :=
    lift_unique a g p e (ep.hom q) hpr hq
  change b.hom (c.hom (a.lift g p e)) = bp.hom ((F.map (pointArrow g rfl rfl)).hom q)
  rw [hLift]
  have hc : c.hom (ep.hom q) = fp.hom ((F.map (pointArrow g rfl rfl)).hom q) := by
    change (F.map (universal G)).hom ((F.map (evaluate (source G) g)).hom q) =
      (F.map (evaluate (target G) g)).hom ((F.map (pointArrow g rfl rfl)).hom q)
    rw [← F.map_comp, ← F.map_comp, eval_univ]
  rw [hc]
  change (F.map (overAtlas (target G))).hom
    ((F.map (evaluate (target G) g)).hom _) = _
  rw [← F.map_comp, eval_over]

theorem left_eq_transport (F : StackMap G H) (g : G.Arr.Pt) {x y : G.Obj.Pt}
    (hs : G.src g = x) (ht : G.tgt g = y)
    (p : (atlasBundle F).total.Pt) (e : (atlasBundle F).proj p = G.src g)
    (hp : (atlasBundle F).proj p = x) :
    leftAct F g p e = pointTransport F g hs ht p hp := by
  subst x
  subst y
  exact left_induced F g p e

theorem left_covers (F : StackMap G H) (g : G.Arr.Pt)
    (p : (atlasBundle F).total.Pt) (e : (atlasBundle F).proj p = G.src g) :
    (atlasBundle F).proj (leftAct F g p e) = G.tgt g := by
  unfold leftAct
  rw [ImageMap.covers, ImageMap.covers]
  change G.tgt ((F.obj (source G)).proj ((F.map (overAtlas (source G))).lift g p e)) = G.tgt g
  exact congrArg G.tgt ((F.map (overAtlas (source G))).lift_proj g p e)

theorem left_anchor (F : StackMap G H) (g : G.Arr.Pt)
    (p : (atlasBundle F).total.Pt) (e : (atlasBundle F).proj p = G.src g) :
    (atlasBundle F).anchor (leftAct F g p e) = (atlasBundle F).anchor p := by
  unfold leftAct
  rw [ImageMap.anchor, ImageMap.anchor]
  let a := F.map (overAtlas (source G))
  calc
    (F.obj (source G)).anchor (a.lift g p e) =
        (atlasBundle F).anchor (a.hom (a.lift g p e)) := (a.anchor _).symm
    _ = (atlasBundle F).anchor p := congrArg _ (a.hom_lift _ _ _)

theorem point_lift_hom (F : StackMap G H) (x : G.Obj.Pt)
    (r : (F.obj (atPoint x)).total.Pt)
    (e : (atlasBundle F).proj ((F.map (overAtlas (atPoint x))).hom r) = x) :
    (F.map (overAtlas (atPoint x))).lift PUnit.unit
      ((F.map (overAtlas (atPoint x))).hom r) e = r := by
  apply lift_unique
  · exact Subsingleton.elim _ _
  · rfl

theorem transport_congr (F : StackMap G H) (g : G.Arr.Pt) {x y : G.Obj.Pt}
    (hs : G.src g = x) (ht : G.tgt g = y)
    (p q : (atlasBundle F).total.Pt) (hp : (atlasBundle F).proj p = x)
    (hq : (atlasBundle F).proj q = x) (h : p = q) :
    pointTransport F g hs ht p hp = pointTransport F g hs ht q hq := by
  subst q
  rfl

theorem transport_comp (F : StackMap G H) {x y z : G.Obj.Pt} (h g : G.Arr.Pt)
    (hs : G.src h = x) (ht : G.tgt h = y) (gs : G.src g = y) (gt : G.tgt g = z)
    (p : (atlasBundle F).total.Pt) (hp : (atlasBundle F).proj p = x)
    (e : (atlasBundle F).proj (pointTransport F h hs ht p hp) = y) :
    pointTransport F g gs gt (pointTransport F h hs ht p hp) e =
      pointTransport F (G.mul g h (gs.trans ht.symm))
        ((G.src_mul _ _ _).trans hs) ((G.tgt_mul _ _ _).trans gt) p hp := by
  let a := F.map (overAtlas (atPoint x))
  let b := F.map (overAtlas (atPoint y))
  let c := F.map (overAtlas (atPoint z))
  let q := a.lift PUnit.unit p hp
  let r := (F.map (pointArrow h hs ht)).hom q
  change c.hom ((F.map (pointArrow g gs gt)).hom (b.lift PUnit.unit (b.hom r) e)) =
    c.hom ((F.map (pointArrow (G.mul g h (gs.trans ht.symm)) _ _)).hom q)
  calc
    c.hom ((F.map (pointArrow g gs gt)).hom (b.lift PUnit.unit (b.hom r) e)) =
        c.hom ((F.map (pointArrow g gs gt)).hom r) :=
      congrArg (fun t => c.hom ((F.map (pointArrow g gs gt)).hom t)) (point_lift_hom F y r e)
    _ = c.hom ((F.map ((pointArrow h hs ht).comp (pointArrow g gs gt))).hom q) :=
      congrArg c.hom (F.map_comp _ _ q).symm
    _ = _ := congrArg (fun k : RegularMap (atPoint x) (atPoint z) => c.hom ((F.map k).hom q))
      (point_comp h g hs ht gs gt)

theorem left_unit (F : StackMap G H) (p : (atlasBundle F).total.Pt) :
    leftAct F (G.unit ((atlasBundle F).proj p)) p (G.src_unit _).symm = p := by
  rw [left_eq_transport F _ (G.src_unit _) (G.tgt_unit _) p _ rfl]
  let x := (atlasBundle F).proj p
  let a := F.map (overAtlas (atPoint x))
  let q := a.lift PUnit.unit p rfl
  change a.hom ((F.map (pointArrow (G.unit x) (G.src_unit x) (G.tgt_unit x))).hom q) = p
  calc
    a.hom ((F.map (pointArrow (G.unit x) (G.src_unit x) (G.tgt_unit x))).hom q) =
        a.hom ((F.map (RegularMap.id (atPoint x))).hom q) :=
      congrArg (fun k : RegularMap (atPoint x) (atPoint x) => a.hom ((F.map k).hom q))
        (point_unit x)
    _ = a.hom q := congrArg a.hom (F.map_id _ q)
    _ = p := a.hom_lift _ _ _

theorem left_mul (F : StackMap G H) (g h : G.Arr.Pt)
    (p : (atlasBundle F).total.Pt) (e : G.src g = G.tgt h)
    (d : (atlasBundle F).proj p = G.src h) :
    leftAct F g (leftAct F h p d) ((left_covers F h p d).trans e.symm) =
      leftAct F (G.mul g h e) p (d.trans (G.src_mul _ _ _).symm) := by
  have he : (atlasBundle F).proj (pointTransport F h rfl rfl p d) = G.tgt h := by
    rw [← left_induced]
    exact left_covers F h p d
  calc
    leftAct F g (leftAct F h p d) _ =
        pointTransport F g e rfl (leftAct F h p d) (left_covers F h p d) :=
      left_eq_transport F g e rfl _ _ _
    _ = pointTransport F g e rfl (pointTransport F h rfl rfl p d) he :=
      transport_congr F g e rfl _ _ _ _ (left_induced F h p d)
    _ = pointTransport F (G.mul g h e) (G.src_mul _ _ _) (G.tgt_mul _ _ _) p d :=
      transport_comp F h g rfl rfl e rfl p d he
    _ = leftAct F (G.mul g h e) p _ := (left_eq_transport F _ _ _ _ _ _).symm

theorem action_congr {X : Space D} (P : RightBundle H X) (p q : P.total.Pt)
    (h : H.Arr.Pt) (dp : H.tgt h = P.anchor p) (dq : H.tgt h = P.anchor q)
    (hp : p = q) : P.act p h dp = P.act q h dq := by
  subst q
  rfl

theorem left_commute (F : StackMap G H) (g : G.Arr.Pt)
    (p : (atlasBundle F).total.Pt) (e : (atlasBundle F).proj p = G.src g)
    (h : H.Arr.Pt) (d : H.tgt h = (atlasBundle F).anchor p) :
    leftAct F g ((atlasBundle F).act p h d) (((atlasBundle F).act_proj p h d).trans e) =
      (atlasBundle F).act (leftAct F g p e) h (d.trans (left_anchor F g p e).symm) := by
  let a := F.map (overAtlas (source G))
  let b := F.map (overAtlas (target G))
  let c := F.map (universal G)
  let q := a.lift g p e
  have hq : a.hom q = p := a.hom_lift _ _ _
  have da : H.tgt h = (F.obj (source G)).anchor q :=
    d.trans ((congrArg (atlasBundle F).anchor hq).symm.trans (a.anchor q))
  let r := (F.obj (source G)).act q h da
  have hr : (F.obj (source G)).proj r = g :=
    ((F.obj (source G)).act_proj q h da).trans (a.lift_proj _ _ _)
  have hrh : a.hom r = (atlasBundle F).act p h d := by
    calc
      a.hom r = (atlasBundle F).act (a.hom q) h (da.trans (a.anchor q).symm) :=
        a.equivariant q h da
      _ = (atlasBundle F).act p h d := action_congr _ _ _ _ _ _ hq
  have hl : a.lift g ((atlasBundle F).act p h d)
      (((atlasBundle F).act_proj p h d).trans e) = r :=
    lift_unique a _ _ _ r hr hrh
  change b.hom (c.hom (a.lift g ((atlasBundle F).act p h d) _)) =
    (atlasBundle F).act (b.hom (c.hom q)) h _
  rw [hl]
  dsimp only [r]
  rw [c.equivariant, b.equivariant]

end OMA.Aux_mo_471905

open OMA.S_mo_471905 OMA.Aux_mo_471905 in
theorem OMA.solution : type_of% @OMA.S_mo_471905.main := by
  intro J D G H F
  exact ⟨{
    act := leftAct F
    smooth := left_smooth F
    covers := left_covers F
    unit := left_unit F
    mul := left_mul F
    anchor := left_anchor F
    commute := left_commute F
    induced := left_induced F }⟩
