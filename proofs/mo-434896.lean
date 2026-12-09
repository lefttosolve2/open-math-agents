import OMAStatements.S_mo_434896

open OMA.S_mo_434896

namespace OMA.P_mo_434896

/-! ### Part 1: Basic Presheaf Lemmas & Directed Colimit Quotient Characterization -/

private theorem pshHom_ext {C : SmallCat} {X Y : Psh C} {f g : PshHom X Y}
    (h : ∀ c x, f.app c x = g.app c x) : f = g := by
  cases f; cases g; congr; funext c x; exact h c x

private theorem dirColimRel_refl {I : DirectedPoset} {C : SmallCat} (D : DirDiag I C)
    (c : C.Ob) (a : Σ i : I.I, (D.obj i).obj c) : DirColimRel D c a a :=
  ⟨a.1, I.refl a.1, I.refl a.1, rfl⟩

private theorem dirColimRel_symm {I : DirectedPoset} {C : SmallCat} (D : DirDiag I C)
    (c : C.Ob) {a b : Σ i : I.I, (D.obj i).obj c} (h : DirColimRel D c a b) :
    DirColimRel D c b a :=
  let ⟨k, hi, hj, heq⟩ := h
  ⟨k, hj, hi, heq.symm⟩

private theorem dirColimRel_trans {I : DirectedPoset} {C : SmallCat} (D : DirDiag I C)
    (c : C.Ob) {a b d : Σ i : I.I, (D.obj i).obj c}
    (h1 : DirColimRel D c a b) (h2 : DirColimRel D c b d) :
    DirColimRel D c a d := by
  rcases h1 with ⟨k1, ha1, hb1, heq1⟩
  rcases h2 with ⟨k2, hb2, hd2, heq2⟩
  rcases I.directed k1 k2 with ⟨k, hk1, hk2⟩
  refine ⟨k, I.trans ha1 hk1, I.trans hd2 hk2, ?_⟩
  have hL : (D.map (I.trans ha1 hk1)).app c a.2 = (D.map (I.trans hb1 hk1)).app c b.2 := by
    rw [D.map_trans ha1 hk1, D.map_trans hb1 hk1]
    exact congrArg ((D.map hk1).app c) heq1
  have hR : (D.map (I.trans hb2 hk2)).app c b.2 = (D.map (I.trans hd2 hk2)).app c d.2 := by
    rw [D.map_trans hb2 hk2, D.map_trans hd2 hk2]
    exact congrArg ((D.map hk2).app c) heq2
  exact hL.trans hR

private theorem dirColim_eq_iff {I : DirectedPoset} {C : SmallCat} (D : DirDiag I C)
    (c : C.Ob) (a b : Σ i : I.I, (D.obj i).obj c) :
    Quot.mk (DirColimRel D c) a = Quot.mk (DirColimRel D c) b ↔ DirColimRel D c a b := by
  constructor
  · intro h
    let P : Quot (DirColimRel D c) → Prop :=
      Quot.lift (fun x => DirColimRel D c a x) fun x y hxy =>
        propext ⟨fun hax => dirColimRel_trans D c hax hxy,
                 fun hay => dirColimRel_trans D c hay (dirColimRel_symm D c hxy)⟩
    have ha : P (Quot.mk (DirColimRel D c) a) := dirColimRel_refl D c a
    rw [h] at ha
    exact ha
  · exact Quot.sound

/-! ### Part 2: Regular Projectivity and Generator Criterion for `coprodRep C` -/

private theorem coprodRep_regularProjective (C : SmallCat) :
    IsRegularProjective (coprodRep C) := by
  intro X Y p hp f
  let s : ∀ c : C.Ob, X.obj c := fun c => Classical.choose (hp c (f.app c ⟨c, C.id c⟩))
  have hs : ∀ c : C.Ob, p.app c (s c) = f.app c ⟨c, C.id c⟩ :=
    fun c => Classical.choose_spec (hp c (f.app c ⟨c, C.id c⟩))
  refine ⟨{ app := fun _ ⟨c, u⟩ => X.map u (s c)
            nat := fun h ⟨c, u⟩ => by
              change X.map (C.comp u h) (s c) = X.map h (X.map u (s c))
              exact X.map_comp u h (s c) }, ?_⟩
  apply pshHom_ext
  intro d ⟨c, u⟩
  change p.app d (X.map u (s c)) = f.app d ⟨c, u⟩
  rw [p.nat, hs]
  have hn := f.nat u ⟨c, C.id c⟩
  change f.app d ⟨c, C.comp (C.id c) u⟩ = Y.map u (f.app c ⟨c, C.id c⟩) at hn
  rw [C.id_comp] at hn
  exact hn.symm

private def yoneda (C : SmallCat) (d : C.Ob) : Psh C where
  obj := fun e => C.Hom e d
  map := fun u v => C.comp v u
  map_id := fun _ v => C.comp_id v
  map_comp := fun g f v => (C.comp_assoc v g f).symm

private def yonedaTwo (C : SmallCat) (d : C.Ob) : Psh C where
  obj := fun e => Bool × C.Hom e d
  map := fun u p => (p.1, C.comp p.2 u)
  map_id := fun _ p => Prod.ext rfl (C.comp_id p.2)
  map_comp := fun g f p => Prod.ext rfl (C.comp_assoc p.2 g f).symm

private theorem coprodRep_isGenerator_iff (C : SmallCat) :
    IsGenerator (coprodRep C) ↔ IsStronglyConnected C := by
  constructor
  · intro hG c d
    by_contra hne
    let f0 : PshHom (yoneda C d) (yonedaTwo C d) :=
      { app := fun _ v => (false, v)
        nat := fun _ _ => rfl }
    let f1 : PshHom (yoneda C d) (yonedaTwo C d) :=
      { app := fun _ v => (true, v)
        nat := fun _ _ => rfl }
    have heq : f0 = f1 := hG f0 f1 fun k =>
      False.elim (hne ⟨k.app c ⟨c, C.id c⟩⟩)
    have hval := congrArg (fun φ : PshHom (yoneda C d) (yonedaTwo C d) => (φ.app d (C.id d)).1) heq
    exact Bool.false_ne_true hval
  · intro hSC X Y f g hfg
    apply pshHom_ext
    intro c x
    classical
    let s : ∀ d : C.Ob, X.obj d := fun d =>
      if hd : d = c then hd ▸ x else X.map (Classical.choice (hSC d c)) x
    have hsc : s c = x := by simp only [s, dif_pos rfl]
    let k : PshHom (coprodRep C) X :=
      { app := fun _ ⟨d, u⟩ => X.map u (s d)
        nat := fun h ⟨d, u⟩ => by
          change X.map (C.comp u h) (s d) = X.map h (X.map u (s d))
          exact X.map_comp u h (s d) }
    have hk := congrArg (fun φ : PshHom (coprodRep C) Y => φ.app c ⟨c, C.id c⟩) (hfg k)
    change f.app c (X.map (C.id c) (s c)) = g.app c (X.map (C.id c) (s c)) at hk
    rw [hsc, X.map_id] at hk
    exact hk

/-! ### Part 3: Filtered Colimits Commute with Finite Limits in `Psh C` -/

private theorem dirColim_terminal_iso (C : SmallCat) (I : DirectedPoset) :
    Nonempty (PshIso (dirColim (terminalDiag I C)) (pshTerminal C)) := by
  refine I.nonempty.elim fun i0 => Nonempty.intro ?_
  refine
    { hom := { app := fun _ _ => PUnit.unit, nat := fun _ _ => rfl }
      inv := { app := fun c _ => Quot.mk (DirColimRel (terminalDiag I C) c) ⟨i0, PUnit.unit⟩
               nat := fun _ _ => rfl }
      inv_hom := ?_
      hom_inv := pshHom_ext fun _ _ => rfl }
  apply pshHom_ext
  intro c q
  induction q using Quot.ind with
  | _ a =>
    rcases I.directed i0 a.1 with ⟨k, hi0, ha⟩
    exact Quot.sound ⟨k, hi0, ha, rfl⟩

private theorem dirColim_prod_iso (C : SmallCat) (I : DirectedPoset) (D1 D2 : DirDiag I C) :
    Nonempty (PshIso (dirColim (prodDiag D1 D2)) (pshProd (dirColim D1) (dirColim D2))) := by
  let hom : PshHom (dirColim (prodDiag D1 D2)) (pshProd (dirColim D1) (dirColim D2)) :=
    { app := fun c =>
        Quot.lift
          (fun a => (Quot.mk (DirColimRel D1 c) ⟨a.1, a.2.1⟩,
                     Quot.mk (DirColimRel D2 c) ⟨a.1, a.2.2⟩))
          (fun a b ⟨k, hi, hj, heq⟩ =>
            Prod.ext
              (Quot.sound ⟨k, hi, hj, congrArg Prod.fst heq⟩)
              (Quot.sound ⟨k, hi, hj, congrArg Prod.snd heq⟩))
      nat := fun f q => by
        induction q using Quot.ind with
        | _ a => rfl }
  let pairMk : ∀ (c : C.Ob) (a : Σ i : I.I, (D1.obj i).obj c)
      (b : Σ j : I.I, (D2.obj j).obj c), (dirColim (prodDiag D1 D2)).obj c :=
    fun c a b =>
      let k := Classical.choose (I.directed a.1 b.1)
      let hk := Classical.choose_spec (I.directed a.1 b.1)
      Quot.mk (DirColimRel (prodDiag D1 D2) c)
        ⟨k, ((D1.map hk.1).app c a.2, (D2.map hk.2).app c b.2)⟩
  have pairMk_eq : ∀ (c : C.Ob) (a : Σ i : I.I, (D1.obj i).obj c)
      (b : Σ j : I.I, (D2.obj j).obj c) (m : I.I) (ha : I.le a.1 m) (hb : I.le b.1 m),
      pairMk c a b = Quot.mk (DirColimRel (prodDiag D1 D2) c)
        ⟨m, ((D1.map ha).app c a.2, (D2.map hb).app c b.2)⟩ := by
    intro c a b m ha hb
    let k := Classical.choose (I.directed a.1 b.1)
    let hk := Classical.choose_spec (I.directed a.1 b.1)
    rcases I.directed k m with ⟨r, hkr, hmr⟩
    refine Quot.sound ⟨r, hkr, hmr, ?_⟩
    apply Prod.ext
    · change ((D1.map hkr).app c ((D1.map hk.1).app c a.2)) =
             ((D1.map hmr).app c ((D1.map ha).app c a.2))
      have h1 := congrArg (fun φ : PshHom _ _ => φ.app c a.2) (D1.map_trans hk.1 hkr)
      have h2 := congrArg (fun φ : PshHom _ _ => φ.app c a.2) (D1.map_trans ha hmr)
      exact h1.symm.trans h2
    · change ((D2.map hkr).app c ((D2.map hk.2).app c b.2)) =
             ((D2.map hmr).app c ((D2.map hb).app c b.2))
      have h1 := congrArg (fun φ : PshHom _ _ => φ.app c b.2) (D2.map_trans hk.2 hkr)
      have h2 := congrArg (fun φ : PshHom _ _ => φ.app c b.2) (D2.map_trans hb hmr)
      exact h1.symm.trans h2
  let invApp : ∀ (c : C.Ob), (dirColim D1).obj c → (dirColim D2).obj c →
      (dirColim (prodDiag D1 D2)).obj c := fun c =>
    Quot.lift
      (fun a => Quot.lift (fun b => pairMk c a b) (fun b1 b2 ⟨k, hb1, hb2, heq⟩ => by
        rcases I.directed a.1 k with ⟨m, ham, hkm⟩
        rw [pairMk_eq c a b1 m ham (I.trans hb1 hkm),
            pairMk_eq c a b2 m ham (I.trans hb2 hkm)]
        congr 2
        refine Prod.ext rfl ?_
        rw [D2.map_trans hb1 hkm, D2.map_trans hb2 hkm]
        exact congrArg ((D2.map hkm).app c) heq))
      (fun a1 a2 ⟨k, ha1, ha2, heq⟩ => by
        funext qb
        induction qb using Quot.ind with
        | _ b =>
          change pairMk c a1 b = pairMk c a2 b
          rcases I.directed k b.1 with ⟨m, hkm, hbm⟩
          rw [pairMk_eq c a1 b m (I.trans ha1 hkm) hbm,
              pairMk_eq c a2 b m (I.trans ha2 hkm) hbm]
          congr 2
          refine Prod.ext ?_ rfl
          rw [D1.map_trans ha1 hkm, D1.map_trans ha2 hkm]
          exact congrArg ((D1.map hkm).app c) heq)
  let inv : PshHom (pshProd (dirColim D1) (dirColim D2)) (dirColim (prodDiag D1 D2)) :=
    { app := fun c p => invApp c p.1 p.2
      nat := fun {c d} f p => by
        rcases p with ⟨qa, qb⟩
        induction qa using Quot.ind with
        | _ a =>
          induction qb using Quot.ind with
          | _ b =>
            change pairMk c ⟨a.1, (D1.obj a.1).map f a.2⟩ ⟨b.1, (D2.obj b.1).map f b.2⟩ =
              (dirColim (prodDiag D1 D2)).map f (pairMk d a b)
            rcases I.directed a.1 b.1 with ⟨m, ham, hbm⟩
            rw [pairMk_eq c _ _ m ham hbm, pairMk_eq d a b m ham hbm]
            change Quot.mk (DirColimRel (prodDiag D1 D2) c)
                     ⟨m, ((D1.map ham).app c ((D1.obj a.1).map f a.2),
                          (D2.map hbm).app c ((D2.obj b.1).map f b.2))⟩ =
                   Quot.mk (DirColimRel (prodDiag D1 D2) c)
                     ⟨m, ((D1.obj m).map f ((D1.map ham).app d a.2),
                          (D2.obj m).map f ((D2.map hbm).app d b.2))⟩
            rw [(D1.map ham).nat, (D2.map hbm).nat] }
  refine Nonempty.intro { hom := hom, inv := inv, inv_hom := ?_, hom_inv := ?_ }
  · apply pshHom_ext
    intro c q
    induction q using Quot.ind with
    | _ a =>
      change pairMk c ⟨a.1, a.2.1⟩ ⟨a.1, a.2.2⟩ = Quot.mk _ a
      rw [pairMk_eq c ⟨a.1, a.2.1⟩ ⟨a.1, a.2.2⟩ a.1 (I.refl a.1) (I.refl a.1)]
      have h1 := congrArg (fun φ : PshHom _ _ => φ.app c a.2.1) (D1.map_refl a.1)
      have h2 := congrArg (fun φ : PshHom _ _ => φ.app c a.2.2) (D2.map_refl a.1)
      change Quot.mk (DirColimRel (prodDiag D1 D2) c)
               ⟨a.1, ((D1.map (I.refl a.1)).app c a.2.1, (D2.map (I.refl a.1)).app c a.2.2)⟩ =
             Quot.mk (DirColimRel (prodDiag D1 D2) c) a
      rw [h1, h2]
      rfl
  · apply pshHom_ext
    intro c p
    rcases p with ⟨qa, qb⟩
    induction qa using Quot.ind with
    | _ a =>
      induction qb using Quot.ind with
      | _ b =>
        change hom.app c (pairMk c a b) = (Quot.mk _ a, Quot.mk _ b)
        rcases I.directed a.1 b.1 with ⟨m, ham, hbm⟩
        rw [pairMk_eq c a b m ham hbm]
        apply Prod.ext
        · exact Quot.sound ⟨m, I.refl m, ham,
            congrArg (fun φ : PshHom _ _ => φ.app c ((D1.map ham).app c a.2)) (D1.map_refl m)⟩
        · exact Quot.sound ⟨m, I.refl m, hbm,
            congrArg (fun φ : PshHom _ _ => φ.app c ((D2.map hbm).app c b.2)) (D2.map_refl m)⟩

private theorem dirColim_eq_iso (C : SmallCat) (I : DirectedPoset)
    {D1 D2 : DirDiag I C} (α β : DirDiagHom D1 D2) :
    Nonempty (PshIso (dirColim (eqDiag α β)) (pshEq (dirColimMap α) (dirColimMap β))) := by
  let hom : PshHom (dirColim (eqDiag α β)) (pshEq (dirColimMap α) (dirColimMap β)) :=
    { app := fun c =>
        Quot.lift
          (fun a => ⟨Quot.mk (DirColimRel D1 c) ⟨a.1, a.2.1⟩, by
            change Quot.mk (DirColimRel D2 c) ⟨a.1, (α.app a.1).app c a.2.1⟩ =
                   Quot.mk (DirColimRel D2 c) ⟨a.1, (β.app a.1).app c a.2.1⟩
            rw [a.2.2]⟩)
          (fun a b ⟨k, hi, hj, heq⟩ => Subtype.ext (Quot.sound ⟨k, hi, hj, congrArg Subtype.val heq⟩))
      nat := fun f q => by
        induction q using Quot.ind with
        | _ a => rfl }
  have hex : ∀ (c : C.Ob) (x : (pshEq (dirColimMap α) (dirColimMap β)).obj c),
      ∃ (k : I.I) (y : (pshEq (α.app k) (β.app k)).obj c),
        Quot.mk (DirColimRel D1 c) ⟨k, y.1⟩ = x.1 := by
    intro c ⟨q, hq⟩
    rcases Quot.exists_rep q with ⟨⟨i, a⟩, rfl⟩
    have hrel := (dirColim_eq_iff D2 c ⟨i, (α.app i).app c a⟩ ⟨i, (β.app i).app c a⟩).mp hq
    rcases hrel with ⟨k, hi1, hi2, heq⟩
    have hα := congrArg (fun φ : PshHom _ _ => φ.app c a) (α.nat hi1)
    have hβ := congrArg (fun φ : PshHom _ _ => φ.app c a) (β.nat hi1)
    refine ⟨k, ⟨(D1.map hi1).app c a, hα.trans (heq.trans hβ.symm)⟩, ?_⟩
    exact Quot.sound ⟨k, I.refl k, hi1,
      congrArg (fun φ : PshHom _ _ => φ.app c ((D1.map hi1).app c a)) (D1.map_refl k)⟩
  have huniq : ∀ (c : C.Ob) (a b : Σ i : I.I, (pshEq (α.app i) (β.app i)).obj c),
      Quot.mk (DirColimRel D1 c) ⟨a.1, a.2.1⟩ = Quot.mk (DirColimRel D1 c) ⟨b.1, b.2.1⟩ →
      Quot.mk (DirColimRel (eqDiag α β) c) a = Quot.mk (DirColimRel (eqDiag α β) c) b := by
    intro c a b heq
    rcases (dirColim_eq_iff D1 c ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩).mp heq with ⟨k, ha, hb, hk⟩
    exact Quot.sound ⟨k, ha, hb, Subtype.ext hk⟩
  let inv : PshHom (pshEq (dirColimMap α) (dirColimMap β)) (dirColim (eqDiag α β)) :=
    { app := fun c x =>
        let k := Classical.choose (hex c x)
        let y := Classical.choose (Classical.choose_spec (hex c x))
        Quot.mk (DirColimRel (eqDiag α β) c) ⟨k, y⟩
      nat := fun {c d} f x => by
        let k1 := Classical.choose (hex c ((pshEq (dirColimMap α) (dirColimMap β)).map f x))
        let y1 := Classical.choose (Classical.choose_spec (hex c ((pshEq (dirColimMap α) (dirColimMap β)).map f x)))
        have hy1 : Quot.mk (DirColimRel D1 c) ⟨k1, y1.1⟩ = (dirColim D1).map f x.1 :=
          Classical.choose_spec (Classical.choose_spec (hex c ((pshEq (dirColimMap α) (dirColimMap β)).map f x)))
        let k2 := Classical.choose (hex d x)
        let y2 := Classical.choose (Classical.choose_spec (hex d x))
        have hy2 : Quot.mk (DirColimRel D1 d) ⟨k2, y2.1⟩ = x.1 :=
          Classical.choose_spec (Classical.choose_spec (hex d x))
        apply huniq c ⟨k1, y1⟩ ⟨k2, (pshEq (α.app k2) (β.app k2)).map f y2⟩
        exact hy1.trans (congrArg ((dirColim D1).map f) hy2.symm) }
  refine Nonempty.intro { hom := hom, inv := inv, inv_hom := ?_, hom_inv := ?_ }
  · apply pshHom_ext
    intro c q
    induction q using Quot.ind with
    | _ a =>
      let k := Classical.choose (hex c (hom.app c (Quot.mk _ a)))
      let y := Classical.choose (Classical.choose_spec (hex c (hom.app c (Quot.mk _ a))))
      have hy : Quot.mk (DirColimRel D1 c) ⟨k, y.1⟩ = Quot.mk (DirColimRel D1 c) ⟨a.1, a.2.1⟩ :=
        Classical.choose_spec (Classical.choose_spec (hex c (hom.app c (Quot.mk _ a))))
      exact huniq c ⟨k, y⟩ a hy
  · apply pshHom_ext
    intro c x
    apply Subtype.ext
    exact Classical.choose_spec (Classical.choose_spec (hex c x))

private theorem filtered_commutes_with_finlim (C : SmallCat) (I : DirectedPoset) :
    FilteredCommutesWithFinLim C I :=
  ⟨dirColim_terminal_iso C I, dirColim_prod_iso C I, fun α β => dirColim_eq_iso C I α β⟩

/-! ### Part 4: Simplicial Sets (`Psh SimplexCat`) Has No Compact Generator -/

private theorem simplex_strongly_connected : IsStronglyConnected SimplexCat :=
  fun _ n => ⟨⟨fun _ => ⟨0, Nat.zero_lt_succ n⟩, fun _ _ _ => Nat.le_refl 0⟩⟩

private def natDirPoset : DirectedPoset where
  I := Nat
  le := Nat.le
  refl := Nat.le_refl
  trans := Nat.le_trans
  nonempty := ⟨0⟩
  directed := fun i j => ⟨max i j, Nat.le_max_left i j, Nat.le_max_right i j⟩

private def InSkel (K : Psh SimplexCat) (m n : Nat) (x : K.obj n) : Prop :=
  ∃ (k : Nat), k ≤ m ∧ ∃ (α : SimplexCat.Hom n k) (y : K.obj k), K.map α y = x

private def skelSub (K : Psh SimplexCat) (m : Nat) : Psh SimplexCat where
  obj := fun n => { x : K.obj n // InSkel K m n x }
  map := fun f x =>
    ⟨K.map f x.1, let ⟨k, hk, α, y, hy⟩ := x.2
      ⟨k, hk, SimplexCat.comp α f, y, (K.map_comp α f y).trans (congrArg (K.map f) hy)⟩⟩
  map_id := fun n x => Subtype.ext (K.map_id n x.1)
  map_comp := fun g f x => Subtype.ext (K.map_comp g f x.1)

private def skelDiag (K : Psh SimplexCat) : DirDiag natDirPoset SimplexCat where
  obj := fun m => skelSub K m
  map := fun h =>
    { app := fun _ x => ⟨x.1, let ⟨k, hk, α, y, hy⟩ := x.2; ⟨k, Nat.le_trans hk h, α, y, hy⟩⟩
      nat := fun _ _ => rfl }
  map_refl := fun _ => pshHom_ext fun _ _ => rfl
  map_trans := fun _ _ => pshHom_ext fun _ _ => rfl

private def toSkelColim (K : Psh SimplexCat) : PshHom K (dirColim (skelDiag K)) where
  app := fun n x =>
    let sx : (skelSub K n).obj n := ⟨x, ⟨n, Nat.le_refl n, SimplexCat.id n, x, K.map_id n x⟩⟩
    Quot.mk (DirColimRel (skelDiag K) n) ⟨n, sx⟩
  nat := fun {m n} f x => by
    refine Quot.sound ⟨(Nat.max m n : Nat), Nat.le_max_left m n, Nat.le_max_right m n, ?_⟩
    exact Subtype.ext rfl

private theorem compact_bounded_skel (K : Psh SimplexCat) (hK : IsCompact K) :
    ∃ N : Nat, ∀ (n : Nat) (x : K.obj n), InSkel K N n x := by
  rcases hK natDirPoset (skelDiag K) (toSkelColim K) with ⟨N, g, hg⟩
  refine ⟨N, fun n x => ?_⟩
  have heq := congrArg (fun φ : PshHom _ _ => φ.app n x) hg
  let gx : (skelSub K N).obj n := g.app n x
  let sx : (skelSub K n).obj n := ⟨x, ⟨n, Nat.le_refl n, SimplexCat.id n, x, K.map_id n x⟩⟩
  have hrel := (dirColim_eq_iff (skelDiag K) n ⟨N, gx⟩ ⟨n, sx⟩).mp heq
  rcases hrel with ⟨_, _, _, hval⟩
  have hgx : gx.1 = x := congrArg Subtype.val hval
  rw [← hgx]
  exact gx.2

private def IsSurj {n m : Nat} (σ : SimplexCat.Hom n m) : Prop :=
  ∀ j : Fin (m + 1), ∃ i : Fin (n + 1), σ.1 i = j

private theorem monotone_surj_le {k M : Nat} (φ : SimplexCat.Hom k M)
    (hsurj : IsSurj φ) : M ≤ k := by
  have hstep : ∀ j : Nat, (hj : j ≤ M) →
      ∃ i : Fin (k + 1), φ.1 i = ⟨j, Nat.lt_succ_of_le hj⟩ ∧ j ≤ i.val := by
    intro j
    induction j with
    | zero =>
      intro hj
      rcases hsurj ⟨0, Nat.lt_succ_of_le hj⟩ with ⟨i, hi⟩
      exact ⟨i, hi, Nat.zero_le i.val⟩
    | succ j ih =>
      intro hj
      rcases ih (Nat.le_of_succ_le hj) with ⟨i0, hi0, hle0⟩
      rcases hsurj ⟨j + 1, Nat.lt_succ_of_le hj⟩ with ⟨i1, hi1⟩
      have hlt : i0.val < i1.val := by
        by_contra hnot
        have hle : i1 ≤ i0 := Nat.le_of_not_lt hnot
        have hmon := φ.2 i1 i0 hle
        rw [hi1, hi0] at hmon
        exact Nat.not_succ_le_self j hmon
      exact ⟨i1, hi1, Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hle0 hlt)⟩
  rcases hstep M (Nat.le_refl M) with ⟨i, _, hMi⟩
  exact Nat.le_of_lt_succ (Nat.lt_of_le_of_lt hMi i.isLt)

private def pushoutRel (M n : Nat) (a b : Bool × SimplexCat.Hom n M) : Prop :=
  a.2 = b.2 ∧ ¬ IsSurj a.2

private def doubleSimplex (M : Nat) : Psh SimplexCat where
  obj := fun n => Quot (pushoutRel M n)
  map := fun {n1 n2} f =>
    Quot.lift (fun a => Quot.mk (pushoutRel M n1) (a.1, SimplexCat.comp a.2 f))
      (fun a b ⟨heq, hns⟩ => Quot.sound ⟨by rw [heq], fun hsurj =>
        hns fun j => let ⟨i, hi⟩ := hsurj j; ⟨f.1 i, hi⟩⟩)
  map_id := fun n q => by
    induction q using Quot.ind with
    | _ a => rfl
  map_comp := fun g f q => by
    induction q using Quot.ind with
    | _ a => rfl

private theorem no_compact_generator_sSet (K : Psh SimplexCat) (hK : IsCompact K) :
    ¬ IsGenerator K := by
  intro hG
  rcases compact_bounded_skel K hK with ⟨N, hN⟩
  let M := N + 1
  let i0 : PshHom (yoneda SimplexCat M) (doubleSimplex M) :=
    { app := fun n σ => Quot.mk (pushoutRel M n) (false, σ)
      nat := fun _ _ => rfl }
  let i1 : PshHom (yoneda SimplexCat M) (doubleSimplex M) :=
    { app := fun n σ => Quot.mk (pushoutRel M n) (true, σ)
      nat := fun _ _ => rfl }
  have hagree : ∀ f : PshHom K (yoneda SimplexCat M), pshComp i0 f = pshComp i1 f := by
    intro f
    apply pshHom_ext
    intro n x
    rcases hN n x with ⟨k, hk, α, y, rfl⟩
    have hfx : f.app n (K.map α y) = SimplexCat.comp (f.app k y) α := f.nat α y
    change Quot.mk (pushoutRel M n) (false, f.app n (K.map α y)) =
           Quot.mk (pushoutRel M n) (true, f.app n (K.map α y))
    refine Quot.sound ⟨rfl, fun hsurj => ?_⟩
    rw [hfx] at hsurj
    have hsurj_fk : IsSurj (f.app k y) := fun j =>
      let ⟨i, hi⟩ := hsurj j; ⟨α.1 i, hi⟩
    have hMk : M ≤ k := monotone_surj_le (f.app k y) hsurj_fk
    exact Nat.not_succ_le_self N (Nat.le_trans hMk hk)
  have heq : i0 = i1 := hG i0 i1 hagree
  have hid : Quot.mk (pushoutRel M M) (false, SimplexCat.id M) =
      Quot.mk (pushoutRel M M) (true, SimplexCat.id M) :=
    congrArg (fun φ : PshHom _ _ => φ.app M (SimplexCat.id M)) heq
  let P : Quot (pushoutRel M M) → Prop :=
    Quot.lift (fun a => a.1 = true ∨ ¬ IsSurj a.2) fun a b ⟨heq2, hns⟩ =>
      propext ⟨fun _ => Or.inr (heq2 ▸ hns), fun _ => Or.inr hns⟩
  have ht : P (Quot.mk (pushoutRel M M) (true, SimplexCat.id M)) := Or.inl rfl
  rw [← hid] at ht
  rcases ht with hft | hns
  · exact Bool.false_ne_true hft
  · exact hns fun j => ⟨j, rfl⟩

/-! ### Part 5: Contrasts (Non-Strongly-Connected & Finitary Positive) -/

private def discreteBoolCat : SmallCat where
  Ob := Bool
  Hom := fun a b => PLift (a = b)
  id := fun _ => ⟨rfl⟩
  comp := fun g f => ⟨f.down.trans g.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

private theorem discreteBool_contrast :
    ¬ IsStronglyConnected discreteBoolCat ∧ ¬ IsGenerator (coprodRep discreteBoolCat) := by
  have hnotSC : ¬ IsStronglyConnected discreteBoolCat := by
    intro hSC
    rcases hSC false true with ⟨⟨h⟩⟩
    exact Bool.false_ne_true h
  exact ⟨hnotSC, fun hG => hnotSC ((coprodRep_isGenerator_iff discreteBoolCat).mp hG)⟩

private def unitCat : SmallCat where
  Ob := PUnit
  Hom := fun _ _ => PUnit
  id := fun _ => PUnit.unit
  comp := fun _ _ => PUnit.unit
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

private theorem unitCat_finitary_contrast :
    IsCompact (coprodRep unitCat) ∧
    IsGenerator (coprodRep unitCat) ∧
    IsRegularProjective (coprodRep unitCat) := by
  refine ⟨?_, (coprodRep_isGenerator_iff unitCat).mpr (fun _ _ => ⟨PUnit.unit⟩),
          coprodRep_regularProjective unitCat⟩
  intro I D f
  rcases Quot.exists_rep (f.app PUnit.unit ⟨PUnit.unit, PUnit.unit⟩) with ⟨⟨i, x⟩, hx⟩
  refine ⟨i, { app := fun _ _ => x
               nat := fun _ _ => ((D.obj i).map_id PUnit.unit x).symm }, ?_⟩
  apply pshHom_ext
  intro c ⟨u, v⟩
  cases c; cases u; cases v
  exact hx

end OMA.P_mo_434896

theorem OMA.solution : type_of% @OMA.S_mo_434896.main :=
  ⟨⟨OMA.P_mo_434896.simplex_strongly_connected,
    (OMA.P_mo_434896.coprodRep_isGenerator_iff SimplexCat).mpr
      OMA.P_mo_434896.simplex_strongly_connected,
    OMA.P_mo_434896.coprodRep_regularProjective SimplexCat,
    OMA.P_mo_434896.no_compact_generator_sSet⟩,
   OMA.P_mo_434896.filtered_commutes_with_finlim,
   OMA.P_mo_434896.coprodRep_isGenerator_iff,
   ⟨OMA.P_mo_434896.discreteBoolCat, OMA.P_mo_434896.discreteBool_contrast⟩,
   ⟨OMA.P_mo_434896.unitCat, coprodRep OMA.P_mo_434896.unitCat,
    OMA.P_mo_434896.unitCat_finitary_contrast⟩⟩
