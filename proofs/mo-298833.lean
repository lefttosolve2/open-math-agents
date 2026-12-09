import OMAStatements.S_mo_298833

open OMA.S_mo_298833

private theorem right_reflects_weq_fib {C D : Cat} {HC : HomotopyCat C} {HD : HomotopyCat D}
    {L : Functor C D} {R : Functor D C}
    (qa : QuillenAdjunction HC HD L R) (hQE : IsQuillenEquiv qa)
    {x y : D.Obj} (hx : HD.Fib x) (hy : HD.Fib y)
    {f : D.Hom x y} (hRf : HC.W (R.map f)) : HD.W f := by
  let qx := HC.Q (R.obj x)
  let q := HC.q_map (R.obj x)
  let g : D.Hom (L.obj qx) x := (qa.adj.homEquiv qx x).symm q
  have hg : HD.W g := (hQE (HC.q_cof (R.obj x)) hx g).mpr (by
    change HC.W (qa.adj.homEquiv qx x ((qa.adj.homEquiv qx x).symm q))
    rw [Equiv.apply_symm_apply]
    exact HC.q_weq (R.obj x))
  have hgf : HD.W (D.comp g f) := (hQE (HC.q_cof (R.obj x)) hy (D.comp g f)).mpr (by
    rw [qa.adj.nat_right]
    change HC.W (C.comp (qa.adj.homEquiv qx x ((qa.adj.homEquiv qx x).symm q)) (R.map f))
    rw [Equiv.apply_symm_apply]
    exact HC.w_comp (HC.q_weq (R.obj x)) hRf)
  exact HD.w_of_comp_right hg hgf

private theorem hoPullback_weq_iff
    {M1 M2 M3 : Cat}
    {HM1 : HomotopyCat M1} {HM2 : HomotopyCat M2} {HM3 : HomotopyCat M3}
    {L1 : Functor M3 M1} {R1 : Functor M1 M3}
    {L2 : Functor M3 M2} {R2 : Functor M2 M3}
    (qa1 : QuillenAdjunction HM3 HM1 L1 R1)
    (qa2 : QuillenAdjunction HM3 HM2 L2 R2)
    (hQE : IsQuillenEquiv qa2)
    {X Y : HoPullbackObj R1 R2}
    (hXfib : HoPullbackFib HM1 HM2 X) (hYfib : HoPullbackFib HM1 HM2 Y)
    (hXloc : HoPullbackLocal HM3 X) (hYloc : HoPullbackLocal HM3 Y)
    (f : HoPullbackHom X Y) :
    HoPullbackWeq HM1 HM2 HM3 f ↔ HM1.W f.f1 := by
  constructor
  · intro hf
    exact hf.1
  · intro hf1
    have hR1f1 : HM3.W (R1.map f.f1) := qa1.R_preserves_weq_fib hXfib.1 hYfib.1 hf1
    have hu_comp : HM3.W (M3.comp X.u (R1.map f.f1)) := HM3.w_comp hXloc.1 hR1f1
    have hf3_u : HM3.W (M3.comp f.f3 Y.u) := f.comm_u.symm ▸ hu_comp
    have hf3 : HM3.W f.f3 := HM3.w_of_comp_left hYloc.1 hf3_u
    have hf3_v : HM3.W (M3.comp f.f3 Y.v) := HM3.w_comp hf3 hYloc.2
    have hv_comp : HM3.W (M3.comp X.v (R2.map f.f2)) := f.comm_v ▸ hf3_v
    have hR2f2 : HM3.W (R2.map f.f2) := HM3.w_of_comp_right hXloc.2 hv_comp
    have hf2 : HM2.W f.f2 := right_reflects_weq_fib qa2 hQE hXfib.2 hYfib.2 hR2f2
    exact ⟨hf1, hf2, hf3⟩

private theorem hoPullback_weq_iff_right
    {M1 M2 M3 : Cat}
    {HM1 : HomotopyCat M1} {HM2 : HomotopyCat M2} {HM3 : HomotopyCat M3}
    {L1 : Functor M3 M1} {R1 : Functor M1 M3}
    {L2 : Functor M3 M2} {R2 : Functor M2 M3}
    (qa1 : QuillenAdjunction HM3 HM1 L1 R1)
    (qa2 : QuillenAdjunction HM3 HM2 L2 R2)
    (hQE1 : IsQuillenEquiv qa1)
    {X Y : HoPullbackObj R1 R2}
    (hXfib : HoPullbackFib HM1 HM2 X) (hYfib : HoPullbackFib HM1 HM2 Y)
    (hXloc : HoPullbackLocal HM3 X) (hYloc : HoPullbackLocal HM3 Y)
    (f : HoPullbackHom X Y) :
    HoPullbackWeq HM1 HM2 HM3 f ↔ HM2.W f.f2 := by
  constructor
  · intro hf
    exact hf.2.1
  · intro hf2
    have hR2f2 : HM3.W (R2.map f.f2) := qa2.R_preserves_weq_fib hXfib.2 hYfib.2 hf2
    have hv_comp : HM3.W (M3.comp X.v (R2.map f.f2)) := HM3.w_comp hXloc.2 hR2f2
    have hf3_v : HM3.W (M3.comp f.f3 Y.v) := f.comm_v.symm ▸ hv_comp
    have hf3 : HM3.W f.f3 := HM3.w_of_comp_left hYloc.2 hf3_v
    have hf3_u : HM3.W (M3.comp f.f3 Y.u) := HM3.w_comp hf3 hYloc.1
    have hu_comp : HM3.W (M3.comp X.u (R1.map f.f1)) := f.comm_u ▸ hf3_u
    have hR1f1 : HM3.W (R1.map f.f1) := HM3.w_of_comp_right hXloc.1 hu_comp
    have hf1 : HM1.W f.f1 := right_reflects_weq_fib qa1 hQE1 hXfib.1 hYfib.1 hR1f1
    exact ⟨hf1, hf2, hf3⟩

private def hoPushoutHomEquiv
    {M1 M2 M3 : Cat}
    {F1 : Functor M3 M1} {G1 : Functor M1 M3} (adj1 : Adjunction F1 G1)
    {F2 : Functor M3 M2} {G2 : Functor M2 M3} (adj2 : Adjunction F2 G2)
    (X Y : HoPushoutObj F1 F2) :
    HoPushoutHom X Y ≃
      HoPullbackHom (hoPushoutToPullback adj1 adj2 X) (hoPushoutToPullback adj1 adj2 Y) where
  toFun := fun f =>
    { f1 := f.f1
      f2 := f.f2
      f3 := f.f3
      comm_u := by
        dsimp only [hoPushoutToPullback]
        rw [← adj1.nat_left, ← f.comm_u, adj1.nat_right]
      comm_v := by
        dsimp only [hoPushoutToPullback]
        rw [← adj2.nat_left, ← f.comm_v, adj2.nat_right] }
  invFun := fun g =>
    { f1 := g.f1
      f2 := g.f2
      f3 := g.f3
      comm_u := by
        apply (adj1.homEquiv X.x3 Y.x1).injective
        exact (adj1.nat_right X.u g.f1).trans (g.comm_u.symm.trans (adj1.nat_left g.f3 Y.u).symm)
      comm_v := by
        apply (adj2.homEquiv X.x3 Y.x2).injective
        exact (adj2.nat_right X.v g.f2).trans (g.comm_v.symm.trans (adj2.nat_left g.f3 Y.v).symm) }
  left_inv := fun f => by cases f; rfl
  right_inv := fun g => by cases g; rfl

theorem OMA.solution : type_of% @OMA.S_mo_298833.main := by
  refine ⟨?p1a, ?p1b, ?p1c, ?p2a, ?p2b, ?p3a, ?p3b, ?p3c⟩
  · -- (1a) Right Quillen homotopy pullback: π1 preserves and reflects weak equivalences
    intro M1 M2 M3 HM1 HM2 HM3 L1 R1 L2 R2 qa1 qa2 hQE X Y hXfib hYfib hXloc hYloc f
    exact hoPullback_weq_iff qa1 qa2 hQE hXfib hYfib hXloc hYloc f
  · -- (1b) Derived section for π1
    intro M1 M2 M3 HM1 HM2 HM3 L1 R1 L2 R2 _qa1 qa2 hQE x1 hx1
    let x3 := HM3.Q (R1.obj x1)
    let x2 := HM2.R (L2.obj x3)
    let u := HM3.q_map (R1.obj x1)
    let v := qa2.adj.homEquiv x3 x2 (HM2.r_map (L2.obj x3))
    refine ⟨⟨x1, x2, x3, u, v⟩, rfl, ⟨hx1, HM2.r_fib (L2.obj x3)⟩, ?_, HM3.q_cof (R1.obj x1)⟩
    refine ⟨HM3.q_weq (R1.obj x1), ?_⟩
    exact (hQE (HM3.q_cof (R1.obj x1)) (HM2.r_fib (L2.obj x3)) (HM2.r_map (L2.obj x3))).mp
      (HM2.r_weq (L2.obj x3))
  · -- (1c) Fiber recovery via adjoint of v
    intro M1 M2 M3 HM2 HM3 R1 L2 R2 qa2 hQE X hX2fib hX3cof hXloc
    refine (hQE hX3cof hX2fib ((qa2.adj.homEquiv X.x3 X.x2).symm X.v)).mpr ?_
    rw [Equiv.apply_symm_apply]
    exact hXloc.2
  · -- (2a) Homotopy pushout ≃ homotopy pullback via adjunction transposition
    intro M1 M2 M3 F1 G1 adj1 F2 G2 adj2
    let objEq : HoPushoutObj F1 F2 ≃ HoPullbackObj G1 G2 :=
      { toFun := hoPushoutToPullback adj1 adj2
        invFun := fun Y =>
          ⟨Y.x1, Y.x2, Y.x3,
            (adj1.homEquiv Y.x3 Y.x1).symm Y.u,
            (adj2.homEquiv Y.x3 Y.x2).symm Y.v⟩
        left_inv := fun X => by
          cases X
          dsimp only [hoPushoutToPullback]
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        right_inv := fun Y => by
          cases Y
          dsimp only [hoPushoutToPullback]
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] }
    refine ⟨objEq, fun _ => rfl, fun X Y => ?_⟩
    exact ⟨hoPushoutHomEquiv adj1 adj2 X Y, fun _ => ⟨rfl, rfl, rfl⟩⟩
  · -- (2b) Left Quillen homotopy pushout along Quillen equivalence F1 ⊣ G1
    intro M1 M2 M3 HM1 HM2 HM3 F1 G1 F2 G2 qa1 qa2 hQE1
    constructor
    · intro X Y hX1 hX2 hY1 hY2 hXloc hYloc f
      let g := hoPushoutHomEquiv qa1.adj qa2.adj X Y f
      exact hoPullback_weq_iff_right qa1 qa2 hQE1 ⟨hX1, hX2⟩ ⟨hY1, hY2⟩ hXloc hYloc g
    · intro x2 hx2
      let x3 := HM3.Q (G2.obj x2)
      let x1 := HM1.R (F1.obj x3)
      let u := HM1.r_map (F1.obj x3)
      let v := (qa2.adj.homEquiv x3 x2).symm (HM3.q_map (G2.obj x2))
      refine ⟨⟨x1, x2, x3, u, v⟩, rfl, HM1.r_fib (F1.obj x3), hx2, HM3.q_cof (G2.obj x2),
        HM1.r_weq (F1.obj x3), ?_⟩
      constructor
      · exact (hQE1 (HM3.q_cof (G2.obj x2)) (HM1.r_fib (F1.obj x3)) u).mp (HM1.r_weq (F1.obj x3))
      · dsimp only [hoPushoutToPullback, v]
        rw [Equiv.apply_symm_apply]
        exact HM3.q_weq (G2.obj x2)
  · -- (3a) Positive witness: non-identity Quillen equivalence UnitCat ⇄ Iso2Cat
    let qa2 : QuillenAdjunction UnitHC Iso2HC unitToIso2 (toUnitFunctor Iso2Cat) :=
      { adj :=
          { homEquiv := fun _ _ =>
              { toFun := fun _ => ()
                invFun := fun _ => ()
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            nat_left := fun _ _ => rfl
            nat_right := fun _ _ => rfl }
        L_preserves_cof := fun _ => trivial
        R_preserves_fib := fun _ => trivial
        L_preserves_weq_cof := fun _ _ _ => trivial
        R_preserves_weq_fib := fun _ _ _ => trivial }
    refine ⟨qa2, fun _ _ _ => Iff.rfl, ?_⟩
    let X : HoPullbackObj (toUnitFunctor ArrowCat) (toUnitFunctor Iso2Cat) :=
      ⟨false, false, (), (), ()⟩
    let Y : HoPullbackObj (toUnitFunctor ArrowCat) (toUnitFunctor Iso2Cat) :=
      ⟨false, true, (), (), ()⟩
    let f : HoPullbackHom X Y := ⟨ArrowCat.id false, (), (), rfl, rfl⟩
    refine ⟨X, Y, f, rfl, Bool.false_ne_true, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
      ⟨rfl, trivial, trivial⟩⟩
  · -- (3b) Negative witness 1: without localization, π1 fails even when R2 = id
    let qa2 : QuillenAdjunction ArrowHC ArrowHC (Functor.id ArrowCat) (Functor.id ArrowCat) :=
      { adj :=
          { homEquiv := fun _ _ => Equiv.refl _
            nat_left := fun _ _ => rfl
            nat_right := fun _ _ => rfl }
        L_preserves_cof := fun h => h
        R_preserves_fib := fun h => h
        L_preserves_weq_cof := fun _ _ h => h
        R_preserves_weq_fib := fun _ _ h => h }
    refine ⟨qa2, fun _ _ _ => Iff.rfl, ?_⟩
    let u_ft : ArrowCat.Hom false true := ()
    let X : HoPullbackObj (Functor.id ArrowCat) (Functor.id ArrowCat) :=
      ⟨true, false, false, u_ft, ArrowCat.id false⟩
    let Y : HoPullbackObj (Functor.id ArrowCat) (Functor.id ArrowCat) :=
      ⟨true, true, true, ArrowCat.id true, ArrowCat.id true⟩
    let f : HoPullbackHom X Y := ⟨ArrowCat.id true, u_ft, u_ft, rfl, rfl⟩
    refine ⟨X, Y, f, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, rfl, ?_⟩
    intro hweq
    exact Bool.false_ne_true hweq.2.1
  · -- (3c) Negative witness 2: without Quillen equivalence on R2, π1 fails even on local objects
    let qa2 : QuillenAdjunction UnitHC ArrowHC unitToArrow (toUnitFunctor ArrowCat) :=
      { adj :=
          { homEquiv := fun _ y =>
              { toFun := fun _ => ()
                invFun := fun _ => by cases y <;> exact ()
                left_inv := fun g => by cases y <;> cases g <;> rfl
                right_inv := fun _ => rfl }
            nat_left := fun _ _ => rfl
            nat_right := fun _ _ => rfl }
        L_preserves_cof := fun _ => trivial
        R_preserves_fib := fun _ => trivial
        L_preserves_weq_cof := fun _ _ _ => rfl
        R_preserves_weq_fib := fun _ _ _ => trivial }
    refine ⟨qa2, ?_, ?_⟩
    · intro hQE
      have hft : ArrowHC.W (show ArrowCat.Hom false true from ()) :=
        (hQE (x := ()) (y := true) trivial trivial ()).mpr trivial
      exact Bool.false_ne_true hft
    · let X : HoPullbackObj (Functor.id UnitCat) (toUnitFunctor ArrowCat) :=
        ⟨(), false, (), (), ()⟩
      let Y : HoPullbackObj (Functor.id UnitCat) (toUnitFunctor ArrowCat) :=
        ⟨(), true, (), (), ()⟩
      let f : HoPullbackHom X Y := ⟨(), (show ArrowCat.Hom false true from ()), (), rfl, rfl⟩
      refine ⟨X, Y, f, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
        ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, ?_⟩
      intro hweq
      exact Bool.false_ne_true hweq.2.1
