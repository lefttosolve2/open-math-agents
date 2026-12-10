import OMAStatements.S_mo_383887

namespace OMA.P_mo_383887

open OMA.S_mo_383887

private theorem bdlHom_ext {L₁ L₂ : BDL} {f g : BDLHom L₁ L₂}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr
  funext x
  exact h x

private theorem gluedData_ext {L_Y L_X T : BDL} {f : BDLHom L_Y L_X}
    {d₁ d₂ : GluedPointData f T}
    (ho : d₁.openSub = d₂.openSub)
    (hy : d₁.yPoint = d₂.yPoint)
    (hx : ∀ x, d₁.xRel x = d₂.xRel x) : d₁ = d₂ := by
  cases d₁ with
  | mk o₁ y₁ x₁ _ _ _ _ _ =>
    cases d₂ with
    | mk o₂ y₂ x₂ _ _ _ _ _ =>
      dsimp only at ho hy hx
      subst ho
      subst hy
      have hx' : x₁ = x₂ := funext hx
      subst hx'
      rfl

private theorem sup_eq_of_le (L : BDL) {a b : L.Carrier} (h : bdlLe L a b) :
    L.sup b a = b := by
  dsimp only [bdlLe] at h
  rw [← h, L.inf_comm, L.sup_inf_self]

private theorem inf_sup_right (L : BDL) (a b c : L.Carrier) :
    L.inf (L.sup a b) c = L.sup (L.inf a c) (L.inf b c) := by
  rw [L.inf_comm, L.inf_sup_left, L.inf_comm c a, L.inf_comm c b]

private def mkXElem {L_Y L_X : BDL} (f : BDLHom L_Y L_X) (x : L_X.Carrier) :
    (gluedFrame f).Carrier :=
  ⟨(x, L_Y.bot), by
    dsimp only [bdlLe]
    rw [f.map_bot, L_X.inf_comm, L_X.inf_bot]⟩

private def mkYElem {L_Y L_X : BDL} (f : BDLHom L_Y L_X) (y : L_Y.Carrier) :
    (gluedFrame f).Carrier :=
  ⟨(f.toFun y, y), by
    dsimp only [bdlLe]
    exact L_X.inf_idem _⟩

private theorem glued_decomp {L_Y L_X : BDL} (f : BDLHom L_Y L_X)
    (a : (gluedFrame f).Carrier) :
    a = (gluedFrame f).sup (mkXElem f a.val.1) (mkYElem f a.val.2) := by
  apply Subtype.ext
  apply Prod.ext
  · exact (sup_eq_of_le L_X a.property).symm
  · dsimp only [gluedFrame, mkXElem, mkYElem]
    rw [L_Y.sup_comm, L_Y.sup_bot]

private theorem cross_absorb {L_Y L_X T : BDL} {f : BDLHom L_Y L_X}
    (d : GluedPointData f T) {x₁ x₂ : L_X.Carrier} {y₂ : L_Y.Carrier}
    (h₂ : bdlLe L_X (f.toFun y₂) x₂) :
    T.sup (d.xRel (L_X.inf x₁ x₂)) (T.inf (d.xRel x₁) (d.yPoint.toFun y₂)) =
    d.xRel (L_X.inf x₁ x₂) := by
  have hx1_le : T.inf (d.xRel x₁) d.openSub = d.xRel x₁ := by
    rw [← d.xRel_top, ← d.xRel_inf, L_X.inf_top]
  have hcross : T.inf (d.xRel x₁) (d.yPoint.toFun y₂) = d.xRel (L_X.inf x₁ (f.toFun y₂)) := by
    calc
      T.inf (d.xRel x₁) (d.yPoint.toFun y₂)
        = T.inf (T.inf (d.xRel x₁) d.openSub) (d.yPoint.toFun y₂) := by rw [hx1_le]
      _ = T.inf (d.xRel x₁) (T.inf d.openSub (d.yPoint.toFun y₂)) := T.inf_assoc _ _ _
      _ = T.inf (d.xRel x₁) (T.inf (d.yPoint.toFun y₂) d.openSub) := by rw [T.inf_comm d.openSub]
      _ = T.inf (d.xRel x₁) (d.xRel (f.toFun y₂)) := by rw [d.compat y₂]
      _ = d.xRel (L_X.inf x₁ (f.toFun y₂)) := (d.xRel_inf _ _).symm
  have hle_x : bdlLe L_X (L_X.inf x₁ (f.toFun y₂)) (L_X.inf x₁ x₂) := by
    dsimp only [bdlLe] at h₂ ⊢
    calc
      L_X.inf (L_X.inf x₁ (f.toFun y₂)) (L_X.inf x₁ x₂)
        = L_X.inf x₁ (L_X.inf (f.toFun y₂) (L_X.inf x₁ x₂)) := L_X.inf_assoc _ _ _
      _ = L_X.inf x₁ (L_X.inf (L_X.inf (f.toFun y₂) x₁) x₂) := by rw [L_X.inf_assoc]
      _ = L_X.inf x₁ (L_X.inf (L_X.inf x₁ (f.toFun y₂)) x₂) := by rw [L_X.inf_comm (f.toFun y₂) x₁]
      _ = L_X.inf x₁ (L_X.inf x₁ (L_X.inf (f.toFun y₂) x₂)) := by rw [L_X.inf_assoc]
      _ = L_X.inf (L_X.inf x₁ x₁) (L_X.inf (f.toFun y₂) x₂) := by rw [← L_X.inf_assoc]
      _ = L_X.inf x₁ (f.toFun y₂) := by rw [L_X.inf_idem, h₂]
  have hle_t : bdlLe T (d.xRel (L_X.inf x₁ (f.toFun y₂))) (d.xRel (L_X.inf x₁ x₂)) := by
    dsimp only [bdlLe] at hle_x ⊢
    rw [← d.xRel_inf, hle_x]
  rw [hcross]
  exact sup_eq_of_le T hle_t

private def gluedToData {L_Y L_X T : BDL} (f : BDLHom L_Y L_X)
    (p : BDLHom (gluedFrame f) T) : GluedPointData f T where
  openSub := p.toFun (gluedOpenElem f)
  yPoint := {
    toFun := fun y => p.toFun (mkYElem f y)
    map_bot := by
      have h : mkYElem f L_Y.bot = (gluedFrame f).bot := by
        apply Subtype.ext; apply Prod.ext
        · exact f.map_bot
        · rfl
      rw [h, p.map_bot]
    map_top := by
      have h : mkYElem f L_Y.top = (gluedFrame f).top := by
        apply Subtype.ext; apply Prod.ext
        · exact f.map_top
        · rfl
      rw [h, p.map_top]
    map_inf := fun y₁ y₂ => by
      have h : mkYElem f (L_Y.inf y₁ y₂) = (gluedFrame f).inf (mkYElem f y₁) (mkYElem f y₂) := by
        apply Subtype.ext; apply Prod.ext
        · exact f.map_inf y₁ y₂
        · rfl
      rw [h, p.map_inf]
    map_sup := fun y₁ y₂ => by
      have h : mkYElem f (L_Y.sup y₁ y₂) = (gluedFrame f).sup (mkYElem f y₁) (mkYElem f y₂) := by
        apply Subtype.ext; apply Prod.ext
        · exact f.map_sup y₁ y₂
        · rfl
      rw [h, p.map_sup]
  }
  xRel x := p.toFun (mkXElem f x)
  xRel_bot := by
    have h : mkXElem f L_X.bot = (gluedFrame f).bot := Subtype.ext (Prod.ext rfl rfl)
    rw [h, p.map_bot]
  xRel_top := rfl
  xRel_inf x₁ x₂ := by
    have h : mkXElem f (L_X.inf x₁ x₂) = (gluedFrame f).inf (mkXElem f x₁) (mkXElem f x₂) := by
      apply Subtype.ext; apply Prod.ext
      · rfl
      · exact (L_Y.inf_idem L_Y.bot).symm
    rw [h, p.map_inf]
  xRel_sup x₁ x₂ := by
    have h : mkXElem f (L_X.sup x₁ x₂) = (gluedFrame f).sup (mkXElem f x₁) (mkXElem f x₂) := by
      apply Subtype.ext; apply Prod.ext
      · rfl
      · exact (L_Y.sup_idem L_Y.bot).symm
    rw [h, p.map_sup]
  compat y := by
    have h : (gluedFrame f).inf (mkYElem f y) (gluedOpenElem f) = mkXElem f (f.toFun y) := by
      apply Subtype.ext; apply Prod.ext
      · exact L_X.inf_top (f.toFun y)
      · exact L_Y.inf_bot y
    rw [← p.map_inf, h]

private def dataToGlued {L_Y L_X T : BDL} (f : BDLHom L_Y L_X)
    (d : GluedPointData f T) : BDLHom (gluedFrame f) T where
  toFun a := T.sup (d.xRel a.val.1) (d.yPoint.toFun a.val.2)
  map_bot := by
    dsimp only [gluedFrame]
    rw [d.xRel_bot, d.yPoint.map_bot, T.sup_bot]
  map_top := by
    dsimp only [gluedFrame]
    rw [d.xRel_top, d.yPoint.map_top, T.sup_top]
  map_sup a b := by
    dsimp only [gluedFrame]
    rw [d.xRel_sup, d.yPoint.map_sup]
    calc
      T.sup (T.sup (d.xRel a.val.1) (d.xRel b.val.1))
            (T.sup (d.yPoint.toFun a.val.2) (d.yPoint.toFun b.val.2))
        = T.sup (d.xRel a.val.1)
            (T.sup (d.xRel b.val.1) (T.sup (d.yPoint.toFun a.val.2) (d.yPoint.toFun b.val.2))) :=
          T.sup_assoc _ _ _
      _ = T.sup (d.xRel a.val.1)
            (T.sup (T.sup (d.xRel b.val.1) (d.yPoint.toFun a.val.2)) (d.yPoint.toFun b.val.2)) := by
          rw [T.sup_assoc]
      _ = T.sup (d.xRel a.val.1)
            (T.sup (T.sup (d.yPoint.toFun a.val.2) (d.xRel b.val.1)) (d.yPoint.toFun b.val.2)) := by
          rw [T.sup_comm (d.xRel b.val.1)]
      _ = T.sup (d.xRel a.val.1)
            (T.sup (d.yPoint.toFun a.val.2) (T.sup (d.xRel b.val.1) (d.yPoint.toFun b.val.2))) := by
          rw [T.sup_assoc]
      _ = T.sup (T.sup (d.xRel a.val.1) (d.yPoint.toFun a.val.2))
            (T.sup (d.xRel b.val.1) (d.yPoint.toFun b.val.2)) := by
          rw [← T.sup_assoc]
  map_inf a b := by
    dsimp only [gluedFrame]
    rw [d.xRel_inf, d.yPoint.map_inf]
    have hc1 : T.sup (d.xRel (L_X.inf a.val.1 b.val.1))
        (T.inf (d.xRel a.val.1) (d.yPoint.toFun b.val.2)) =
        d.xRel (L_X.inf a.val.1 b.val.1) := cross_absorb d b.property
    have hc2 : T.sup (d.xRel (L_X.inf a.val.1 b.val.1))
        (T.inf (d.yPoint.toFun a.val.2) (d.xRel b.val.1)) =
        d.xRel (L_X.inf a.val.1 b.val.1) := by
      rw [T.inf_comm (d.yPoint.toFun a.val.2), L_X.inf_comm a.val.1 b.val.1]
      exact cross_absorb d a.property
    rw [d.xRel_inf] at hc1 hc2
    symm
    calc
      T.inf (T.sup (d.xRel a.val.1) (d.yPoint.toFun a.val.2))
            (T.sup (d.xRel b.val.1) (d.yPoint.toFun b.val.2))
        = T.sup (T.inf (d.xRel a.val.1) (T.sup (d.xRel b.val.1) (d.yPoint.toFun b.val.2)))
                (T.inf (d.yPoint.toFun a.val.2) (T.sup (d.xRel b.val.1) (d.yPoint.toFun b.val.2))) :=
          inf_sup_right T _ _ _
      _ = T.sup (T.sup (T.inf (d.xRel a.val.1) (d.xRel b.val.1))
                       (T.inf (d.xRel a.val.1) (d.yPoint.toFun b.val.2)))
                (T.sup (T.inf (d.yPoint.toFun a.val.2) (d.xRel b.val.1))
                       (T.inf (d.yPoint.toFun a.val.2) (d.yPoint.toFun b.val.2))) := by
          rw [T.inf_sup_left, T.inf_sup_left]
      _ = T.sup (T.inf (d.xRel a.val.1) (d.xRel b.val.1))
                (T.sup (T.inf (d.yPoint.toFun a.val.2) (d.xRel b.val.1))
                       (T.inf (d.yPoint.toFun a.val.2) (d.yPoint.toFun b.val.2))) := by
          rw [hc1]
      _ = T.sup (T.sup (T.inf (d.xRel a.val.1) (d.xRel b.val.1))
                       (T.inf (d.yPoint.toFun a.val.2) (d.xRel b.val.1)))
                (T.inf (d.yPoint.toFun a.val.2) (d.yPoint.toFun b.val.2)) := by
          rw [← T.sup_assoc]
      _ = T.sup (T.inf (d.xRel a.val.1) (d.xRel b.val.1))
                (T.inf (d.yPoint.toFun a.val.2) (d.yPoint.toFun b.val.2)) := by
          rw [hc2]

private def gluedPointEquiv {L_Y L_X : BDL} (f : BDLHom L_Y L_X) (T : BDL) :
    Equiv (BDLHom (gluedFrame f) T) (GluedPointData f T) where
  toFun := gluedToData f
  invFun := dataToGlued f
  left_inv p := by
    apply bdlHom_ext
    intro a
    dsimp only [dataToGlued, gluedToData]
    rw [← p.map_sup, ← glued_decomp f a]
  right_inv d := by
    apply gluedData_ext
    · dsimp only [gluedToData, dataToGlued, gluedOpenElem]
      rw [d.xRel_top, d.yPoint.map_bot, T.sup_bot]
    · apply bdlHom_ext
      intro y
      dsimp only [gluedToData, dataToGlued, mkYElem]
      rw [← d.compat y, T.sup_comm, T.sup_inf_self]
    · intro x
      dsimp only [gluedToData, dataToGlued, mkXElem]
      rw [d.yPoint.map_bot, T.sup_bot]

private def boolGluedDataEquiv {L_Y L_X : BDL} (f : BDLHom L_Y L_X) :
    Equiv (GluedPointData f boolBDL) (BDLHom L_X boolBDL ⊕ BDLHom L_Y boolBDL) where
  toFun d :=
    match h : d.openSub with
    | true => Sum.inl ⟨d.xRel, d.xRel_bot, by rw [d.xRel_top, h]; rfl, d.xRel_inf, d.xRel_sup⟩
    | false => Sum.inr d.yPoint
  invFun s :=
    match s with
    | Sum.inl rx => {
        openSub := true
        yPoint := bdlComp rx f
        xRel := rx.toFun
        xRel_bot := rx.map_bot
        xRel_top := rx.map_top
        xRel_inf := rx.map_inf
        xRel_sup := rx.map_sup
        compat := fun y => Bool.and_true (rx.toFun (f.toFun y))
      }
    | Sum.inr qy => {
        openSub := false
        yPoint := qy
        xRel := fun _ => false
        xRel_bot := rfl
        xRel_top := rfl
        xRel_inf := fun _ _ => rfl
        xRel_sup := fun _ _ => rfl
        compat := fun y => Bool.and_false (qy.toFun y)
      }
  left_inv d := by
    cases d with
    | mk o yP xR xb xt xi xs hc =>
      cases o with
      | true =>
        apply gluedData_ext
        · rfl
        · apply bdlHom_ext
          intro y
          have hcy := hc y
          have htop : boolBDL.inf (yP.toFun y) boolBDL.top = yP.toFun y := boolBDL.inf_top (yP.toFun y)
          exact (hcy.symm.trans htop)
        · intro _; rfl
      | false =>
        apply gluedData_ext
        · rfl
        · rfl
        · intro x
          have hx : xR x = boolBDL.inf (xR x) (xR L_X.top) := by
            rw [← xi, L_X.inf_top]
          rw [xt] at hx
          have hb : boolBDL.inf (xR x) boolBDL.bot = boolBDL.bot := boolBDL.inf_bot (xR x)
          exact (hx.trans hb).symm
  right_inv s := by
    cases s with
    | inl rx => rfl
    | inr qy => rfl

private theorem part1 {L_Y L_X : BDL} (f : BDLHom L_Y L_X) (T : BDL) :
    Nonempty (Equiv (BDLHom (gluedFrame f) T) (GluedPointData f T)) :=
  ⟨gluedPointEquiv f T⟩

private theorem part2 {L_Y L_X : BDL} (f : BDLHom L_Y L_X) :
    Nonempty (Equiv (BDLHom (gluedFrame f) boolBDL)
      (BDLHom L_X boolBDL ⊕ BDLHom L_Y boolBDL)) :=
  ⟨(gluedPointEquiv f boolBDL).trans (boolGluedDataEquiv f)⟩

private theorem part3_three_elems :
    sierpBDL.bot ≠ gluedOpenElem (bdlId boolBDL) ∧
    gluedOpenElem (bdlId boolBDL) ≠ sierpBDL.top ∧
    sierpBDL.bot ≠ sierpBDL.top := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun a => a.val.1) h
    cases h1
  · intro h
    have h2 := congrArg (fun a => a.val.2) h
    cases h2
  · intro h
    have h1 := congrArg (fun a => a.val.1) h
    cases h1

private theorem part3_two_pts :
    ∃ p q : BDLHom sierpBDL boolBDL, p ≠ q := by
  let p : BDLHom sierpBDL boolBDL := {
    toFun := fun a => a.val.1
    map_bot := rfl
    map_top := rfl
    map_inf := fun _ _ => rfl
    map_sup := fun _ _ => rfl
  }
  let q : BDLHom sierpBDL boolBDL := {
    toFun := fun a => a.val.2
    map_bot := rfl
    map_top := rfl
    map_inf := fun _ _ => rfl
    map_sup := fun _ _ => rfl
  }
  refine ⟨p, q, ?_⟩
  intro h
  have hu := congrArg (fun (f : BDLHom sierpBDL boolBDL) => f.toFun (gluedOpenElem (bdlId boolBDL))) h
  cases hu

private theorem part3_nonsplit :
    ∃ d : GluedPointData (bdlId boolBDL) sierpBDL,
      d.openSub ≠ sierpBDL.bot ∧ d.openSub ≠ sierpBDL.top := by
  refine ⟨gluedToData (bdlId boolBDL) (bdlId sierpBDL), ?_, ?_⟩
  · exact part3_three_elems.1.symm
  · exact part3_three_elems.2.1

end OMA.P_mo_383887

theorem OMA.solution : type_of% @OMA.S_mo_383887.main :=
  ⟨OMA.P_mo_383887.part1,
   OMA.P_mo_383887.part2,
   ⟨OMA.P_mo_383887.part3_three_elems,
    OMA.P_mo_383887.part3_two_pts,
    OMA.P_mo_383887.part3_nonsplit⟩⟩
