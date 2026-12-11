import OMAStatements.S_mo_471905

open OMA.S_mo_471905

namespace OMA.P_mo_471905

universe u v
variable {J : Type v} {D : J → Type u} {G H : SmoothGroupoid D}

theorem map_ext {X Y : Presentation G} (a b : RegularMap X Y)
    (hb : a.base = b.base) (hl : a.label = b.label) : a = b := by
  cases a
  cases b
  cases hb
  cases hl
  rfl

theorem left_unit (a b : G.Arr.Pt) (e : G.src a = G.tgt b)
    (ha : a = G.unit (G.tgt b)) : G.mul a b e = b := by
  subst a
  exact G.unit_mul b

theorem eval_atlas (X : Presentation G) (x : X.base.Pt) :
    (evaluate X x).comp (overAtlas X) = overAtlas (atPoint (X.obj x)) := by
  apply map_ext
  · rfl
  · funext z
    apply left_unit
    change G.unit (X.obj x) = G.unit (G.tgt (G.unit (X.obj x)))
    rw [G.tgt_unit]

theorem eval_univ (g : G.Arr.Pt) :
    (evaluate (source G) g).comp (universal G) =
      (pointArrow g rfl rfl).comp (evaluate (target G) g) := by
  apply map_ext
  · rfl
  · funext z
    exact (G.mul_unit g).trans (G.unit_mul g).symm

theorem point_unit (x : G.Obj.Pt) :
    pointArrow (G.unit x) (G.src_unit x) (G.tgt_unit x) =
      RegularMap.id (atPoint x) := by
  apply map_ext <;> rfl

theorem point_comp {x y z : G.Obj.Pt} (g h : G.Arr.Pt)
    (hs : G.src h = x) (ht : G.tgt h = y) (gs : G.src g = y) (gt : G.tgt g = z) :
    (pointArrow h hs ht).comp (pointArrow g gs gt) =
      pointArrow (G.mul g h (gs.trans ht.symm))
        ((G.src_mul _ _ _).trans hs) ((G.tgt_mul _ _ _).trans gt) := by
  apply map_ext <;> rfl

theorem lift_unique {X Y : Presentation G} {a : RegularMap X Y}
    {P : RightBundle H X.base} {Q : RightBundle H Y.base} (M : ImageMap a P Q)
    (x : X.base.Pt) (q : Q.total.Pt) (e : Q.proj q = a.base x)
    (p : P.total.Pt) (hp : P.proj p = x) (hq : M.hom p = q) :
    M.lift x q e = p := by
  subst x
  subst q
  exact M.lift_hom p

abbrev A (F : StackMap G H) (x : G.Obj.Pt) := F.map (overAtlas (atPoint x))
abbrev S (F : StackMap G H) := F.map (overAtlas (source G))
abbrev T (F : StackMap G H) := F.map (overAtlas (target G))
abbrev U (F : StackMap G H) := F.map (universal G)
abbrev B (F : StackMap G H) {x y : G.Obj.Pt} (g : G.Arr.Pt)
    (hs : G.src g = x) (ht : G.tgt g = y) := F.map (pointArrow g hs ht)

def act (F : StackMap G H) (g : G.Arr.Pt) (p : (atlasBundle F).total.Pt)
    (e : (atlasBundle F).proj p = G.src g) :=
  (T F).hom ((U F).hom ((S F).lift g p e))

theorem act_point (F : StackMap G H) (g : G.Arr.Pt) (p : (atlasBundle F).total.Pt)
    (e : (atlasBundle F).proj p = G.src g) :
    act F g p e = pointTransport F g rfl rfl p e := by
  let q := (A F (G.src g)).lift PUnit.unit p e
  let m := F.map (evaluate (source G) g)
  have hq : (S F).hom (m.hom q) = p := calc
    _ = (F.map ((evaluate (source G) g).comp (overAtlas (source G)))).hom q :=
      (F.map_comp _ _ _).symm
    _ = (A F (G.src g)).hom q := by rw [eval_atlas]
    _ = p := (A F (G.src g)).hom_lift _ _ _
  have hl : (S F).lift g p e = m.hom q :=
    lift_unique _ _ _ _ _ (m.covers q) hq
  change (T F).hom ((U F).hom ((S F).lift g p e)) =
    (A F (G.tgt g)).hom ((B F g rfl rfl).hom q)
  rw [hl]
  calc
    _ = (T F).hom ((F.map ((evaluate (source G) g).comp (universal G))).hom q) :=
      congrArg (T F).hom (F.map_comp _ _ _).symm
    _ = (T F).hom ((F.map ((pointArrow g rfl rfl).comp (evaluate (target G) g))).hom q) := by
      rw [eval_univ]
    _ = (T F).hom ((F.map (evaluate (target G) g)).hom ((B F g rfl rfl).hom q)) :=
      congrArg (T F).hom (F.map_comp _ _ _)
    _ = (F.map ((evaluate (target G) g).comp (overAtlas (target G)))).hom
      ((B F g rfl rfl).hom q) := (F.map_comp _ _ _).symm
    _ = _ := by rw [eval_atlas]

theorem act_of_point (F : StackMap G H) {x y : G.Obj.Pt} (g : G.Arr.Pt)
    (hs : G.src g = x) (ht : G.tgt g = y) (p : (atlasBundle F).total.Pt)
    (e : (atlasBundle F).proj p = G.src g)
    (q : (F.obj (atPoint x)).total.Pt) (hq : (A F x).hom q = p) :
    act F g p e = (A F y).hom ((B F g hs ht).hom q) := by
  subst x
  subst y
  rw [act_point]
  change (A F (G.tgt g)).hom ((B F g rfl rfl).hom
    ((A F (G.src g)).lift PUnit.unit p e)) = _
  exact congrArg (fun r => (A F (G.tgt g)).hom ((B F g rfl rfl).hom r))
    (lift_unique (A F (G.src g)) PUnit.unit p e q (Subsingleton.elim _ _) hq)

theorem act_covers (F : StackMap G H) (g : G.Arr.Pt) (p : (atlasBundle F).total.Pt)
    (e : (atlasBundle F).proj p = G.src g) :
    (atlasBundle F).proj (act F g p e) = G.tgt g := by
  unfold act
  calc
    _ = G.tgt ((F.obj (target G)).proj ((U F).hom ((S F).lift g p e))) :=
      (T F).covers _
    _ = G.tgt ((F.obj (source G)).proj ((S F).lift g p e)) :=
      congrArg G.tgt ((U F).covers _)
    _ = G.tgt g := congrArg G.tgt ((S F).lift_proj g p e)

theorem lift_anchor {X Y : Presentation G} {a : RegularMap X Y}
    {P : RightBundle H X.base} {Q : RightBundle H Y.base} (M : ImageMap a P Q)
    (x : X.base.Pt) (q : Q.total.Pt) (e : Q.proj q = a.base x) :
    P.anchor (M.lift x q e) = Q.anchor q := by
  rw [← M.anchor, M.hom_lift]

theorem act_anchor (F : StackMap G H) (g : G.Arr.Pt) (p : (atlasBundle F).total.Pt)
    (e : (atlasBundle F).proj p = G.src g) :
    (atlasBundle F).anchor (act F g p e) = (atlasBundle F).anchor p := by
  unfold act
  rw [(T F).anchor, (U F).anchor]
  exact lift_anchor (S F) g p e

theorem right_act_congr {X : Space D} (P : RightBundle H X)
    (p q : P.total.Pt) (h : H.Arr.Pt) (d : H.tgt h = P.anchor p)
    (d' : H.tgt h = P.anchor q) (hp : p = q) : P.act p h d = P.act q h d' := by
  subst q
  rfl

theorem act_commute (F : StackMap G H) (g : G.Arr.Pt) (p : (atlasBundle F).total.Pt)
    (e : (atlasBundle F).proj p = G.src g) (h : H.Arr.Pt)
    (d : H.tgt h = (atlasBundle F).anchor p) :
    act F g ((atlasBundle F).act p h d) (((atlasBundle F).act_proj p h d).trans e) =
      (atlasBundle F).act (act F g p e) h (d.trans (act_anchor F g p e).symm) := by
  let q := (S F).lift g p e
  let P := F.obj (source G)
  have dq : H.tgt h = P.anchor q := d.trans (lift_anchor (S F) g p e).symm
  have hl : (S F).lift g ((atlasBundle F).act p h d) (((atlasBundle F).act_proj p h d).trans e) =
      P.act q h dq := by
    apply lift_unique
    · exact (P.act_proj q h dq).trans ((S F).lift_proj g p e)
    · rw [(S F).equivariant]
      exact right_act_congr _ _ _ _ _ _ ((S F).hom_lift g p e)
  unfold act
  rw [hl, (U F).equivariant, (T F).equivariant]

end OMA.P_mo_471905

open OMA.P_mo_471905

theorem OMA.solution : type_of% @OMA.S_mo_471905.main := by
  intro J D G H F
  refine ⟨{ act := act F
            smooth := ?_
            covers := act_covers F
            unit := ?_
            mul := ?_
            anchor := act_anchor F
            commute := act_commute F
            induced := act_point F }⟩
  · intro j g p e hg hp
    exact (T F).smooth j _ ((U F).smooth j _ ((S F).lift_smooth j g p e hg hp))
  · intro p
    let x := (atlasBundle F).proj p
    let q := (A F x).lift PUnit.unit p rfl
    have hq : (A F x).hom q = p := (A F x).hom_lift _ _ _
    calc
      _ = (A F x).hom ((B F (G.unit x) (G.src_unit x) (G.tgt_unit x)).hom q) :=
        act_of_point F _ _ _ _ _ q hq
      _ = (A F x).hom ((F.map (RegularMap.id (atPoint x))).hom q) :=
        congrArg (fun a : RegularMap (atPoint x) (atPoint x) => (A F x).hom ((F.map a).hom q))
          (point_unit x)
      _ = (A F x).hom q := congrArg (A F x).hom (F.map_id _ _)
      _ = p := hq
  · intro g h p e d
    let q := (A F (G.src h)).lift PUnit.unit p d
    have hq : (A F (G.src h)).hom q = p := (A F _).hom_lift _ _ _
    have hh := act_of_point F h rfl rfl p d q hq
    calc
      _ = (A F (G.tgt g)).hom ((B F g e rfl).hom ((B F h rfl rfl).hom q)) :=
        act_of_point F g e rfl _ _ _ hh.symm
      _ = (A F (G.tgt g)).hom ((F.map ((pointArrow h rfl rfl).comp (pointArrow g e rfl))).hom q) :=
        congrArg (A F (G.tgt g)).hom (F.map_comp _ _ _).symm
      _ = (A F (G.tgt g)).hom ((B F (G.mul g h e) (G.src_mul _ _ _) (G.tgt_mul _ _ _)).hom q) := by
        rw [point_comp]
      _ = _ := (act_of_point F _ _ _ p _ q hq).symm
