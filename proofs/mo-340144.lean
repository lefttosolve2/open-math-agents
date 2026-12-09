import OMAStatements.S_mo_340144

open OMA.S_mo_340144

namespace OMA.P_mo_340144

/-! ## Part 1: Closure Properties of `IsColimOpen` and Dense-Open Intersection -/

private theorem colimOpen_true (C : SmallCat) : IsColimOpen C (fun _ => True) := by
  intro I D X ⟨c, hc⟩ _
  refine ⟨⟨fun a => c.leg a.1, fun f => c.comm f⟩, ?_⟩
  intro Y d'
  let d : Cocone D Y :=
    { leg := fun i => d'.leg ⟨i, trivial⟩
      comm := fun {i j} f => d'.comm (i := ⟨i, trivial⟩) (j := ⟨j, trivial⟩) f }
  rcases hc Y d with ⟨u, hu, huniq⟩
  refine ⟨u, fun a => hu a.1, fun v hv => huniq v (fun i => hv ⟨i, trivial⟩)⟩

private theorem colimOpen_false (C : SmallCat) : IsColimOpen C (fun _ => False) := by
  intro _ _ _ _ hF
  exact False.elim hF

private theorem colimOpen_inter (C : SmallCat) (U V : C.Obj → Prop)
    (hU : IsColimOpen C U) (hV : IsColimOpen C V) :
    IsColimOpen C (fun x => U x ∧ V x) := by
  intro I D X hX ⟨hUX, hVX⟩
  have h1 : IsColimit (restrictDiagram D U) X := hU I D X hX hUX
  have h2 : IsColimit (restrictDiagram (restrictDiagram D U) V) X :=
    hV _ (restrictDiagram D U) X h1 hVX
  rcases h2 with ⟨c, hc⟩
  refine ⟨⟨fun a => c.leg ⟨⟨a.1, a.2.1⟩, a.2.2⟩,
    fun {a b} f => c.comm (i := ⟨⟨a.1, a.2.1⟩, a.2.2⟩) (j := ⟨⟨b.1, b.2.1⟩, b.2.2⟩) f⟩, ?_⟩
  intro Y d'
  let d : Cocone (restrictDiagram (restrictDiagram D U) V) Y :=
    { leg := fun b => d'.leg ⟨b.1.1, ⟨b.1.2, b.2⟩⟩
      comm := fun {a b} f =>
        d'.comm (i := ⟨a.1.1, ⟨a.1.2, a.2⟩⟩) (j := ⟨b.1.1, ⟨b.1.2, b.2⟩⟩) f }
  rcases hc Y d with ⟨u, hu, huniq⟩
  refine ⟨u, fun a => hu ⟨⟨a.1, a.2.1⟩, a.2.2⟩,
    fun v hv => huniq v (fun b => hv ⟨b.1.1, ⟨b.1.2, b.2⟩⟩)⟩

private theorem colimClosure_inter_of_open (C : SmallCat) (U V : C.Obj → Prop)
    (hV : IsColimOpen C V) {X : C.Obj} (hU : ColimClosure C U X) (hVX : V X) :
    ColimClosure C (fun x => U x ∧ V x) X := by
  induction hU with
  | base hu =>
    exact ColimClosure.base ⟨hu, hVX⟩
  | colim D _ hcolim ih =>
    have hcolimV : IsColimit (restrictDiagram D V) _ := hV _ D _ hcolim hVX
    exact ColimClosure.colim (restrictDiagram D V) (fun a => ih a.1 a.2) hcolimV

private theorem colimClosure_inter_of_dense_open (C : SmallCat) (U V : C.Obj → Prop)
    (hUd : IsDense C U) (hVo : IsColimOpen C V) {Y : C.Obj} (hVY : ColimClosure C V Y) :
    ColimClosure C (fun x => U x ∧ V x) Y := by
  induction hVY with
  | base hv =>
    exact colimClosure_inter_of_open C U V hVo (hUd _) hv
  | colim D _ hcolim ih =>
    exact ColimClosure.colim D ih hcolim

private theorem dense_inter_open (C : SmallCat) (U V : C.Obj → Prop)
    (hU : IsDense C U) (hV : IsDense C V) (hVo : IsColimOpen C V) :
    IsDense C (fun x => U x ∧ V x) := by
  intro X
  exact colimClosure_inter_of_dense_open C U V hU hVo (hV X)

/-! ## Part 2: Poset Specialization -/

private theorem poset_downwardClosed_open (P : SmallPoset) (V : P.Elem → Prop)
    (hdown : IsDownwardClosed P V) : IsColimOpen (posetCat P) V := by
  intro I D X ⟨c, hc⟩ hVX
  have hmem : ∀ i : I.Obj, V (D.obj i) := fun i => hdown X (D.obj i) (c.leg i).down hVX
  refine ⟨⟨fun a => c.leg a.1, fun f => c.comm f⟩, ?_⟩
  intro Y d'
  let d : Cocone D Y :=
    { leg := fun i => d'.leg ⟨i, hmem i⟩
      comm := fun _ => rfl }
  rcases hc Y d with ⟨u, hu, huniq⟩
  refine ⟨u, fun a => hu a.1, fun v hv => huniq v (fun i => hv ⟨i, hmem i⟩)⟩

/-! ## Part 3: Small Shape Categories (Empty, Discrete Pair, Parallel Pair) -/

private def emptyCat : SmallCat where
  Obj := PEmpty
  Hom _ _ := PEmpty
  id a := PEmpty.elim a
  comp _ f := PEmpty.elim f
  id_comp f := PEmpty.elim f
  comp_id f := PEmpty.elim f
  comp_assoc _ _ f := PEmpty.elim f

private def emptyDiagram (C : SmallCat) : Diagram emptyCat C where
  obj a := PEmpty.elim a
  map f := PEmpty.elim f
  map_id a := PEmpty.elim a
  map_comp _ f := PEmpty.elim f

private def pairCat : SmallCat where
  Obj := Bool
  Hom a b := PLift (a = b)
  id _ := PLift.up rfl
  comp g f := PLift.up (f.down.trans g.down)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

private def pairDiagram (C : SmallCat) (A B : C.Obj) : Diagram pairCat C where
  obj b := match (b : Bool) with
    | true => A
    | false => B
  map {i j} f := by
    cases f with
    | up h =>
      subst h
      exact C.id _
  map_id _ := rfl
  map_comp {i j k} g f := by
    cases f with
    | up hf =>
      cases g with
      | up hg =>
        subst hf
        subst hg
        exact (C.id_comp _).symm

private def parallelHom : Bool → Bool → Type
  | false, false => Unit
  | true, true => Unit
  | false, true => Bool
  | true, false => PEmpty

private def parallelId : (b : Bool) → parallelHom b b
  | false => ()
  | true => ()

private def parallelComp : {a b c : Bool} → parallelHom b c → parallelHom a b → parallelHom a c
  | false, false, false, _, _ => ()
  | false, false, true, g, _ => g
  | false, true, true, _, f => f
  | true, true, true, _, _ => ()
  | true, false, _, _, f => PEmpty.elim f
  | _, true, false, g, _ => PEmpty.elim g

private def parallelCat : SmallCat where
  Obj := Bool
  Hom := parallelHom
  id := parallelId
  comp := parallelComp
  id_comp := by
    intro a b f
    cases a <;> cases b
    · cases f; rfl
    · rfl
    · exact PEmpty.elim f
    · cases f; rfl
  comp_id := by
    intro a b f
    cases a <;> cases b
    · cases f; rfl
    · rfl
    · exact PEmpty.elim f
    · cases f; rfl
  comp_assoc := by
    intro a b c d h g f
    cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | exact PEmpty.elim f | exact PEmpty.elim g | exact PEmpty.elim h

/-! ## Part 4: Positive Witness on `bool3Cat` -/

private theorem bool3_join_colimit (a b c : bool3Cat.Obj)
    (ha : bool3Poset.le a c) (hb : bool3Poset.le b c)
    (huniv : ∀ y : bool3Cat.Obj, bool3Poset.le a y → bool3Poset.le b y → bool3Poset.le c y) :
    IsColimit (pairDiagram bool3Cat a b) c := by
  let coc : Cocone (pairDiagram bool3Cat a b) c :=
    { leg := fun i => match i with
        | true => PLift.up ha
        | false => PLift.up hb
      comm := fun {i j} f => by
        cases f with
        | up h =>
          subst h
          rfl }
  refine ⟨coc, ?_⟩
  intro y d
  have hay : bool3Poset.le a y := (d.leg true).down
  have hby : bool3Poset.le b y := (d.leg false).down
  refine ⟨PLift.up (huniv y hay hby), ?_, ?_⟩
  · intro i
    cases i <;> rfl
  · intro v _
    cases v
    rfl

private theorem bool3_dense_of_atoms (U : bool3Cat.Obj → Prop)
    (h000 : U (false, false, false))
    (h100 : U (true, false, false))
    (h010 : U (false, true, false))
    (h001 : U (false, false, true)) :
    IsDense bool3Cat U := by
  have c110 : ColimClosure bool3Cat U (true, true, false) := by
    refine ColimClosure.colim (pairDiagram bool3Cat (true, false, false) (false, true, false)) ?_ ?_
    · intro i
      cases i
      · exact ColimClosure.base h010
      · exact ColimClosure.base h100
    · refine bool3_join_colimit _ _ _ ?_ ?_ ?_
      · exact ⟨fun _ => rfl, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
      · exact ⟨fun h => Bool.noConfusion h, fun _ => rfl, fun h => Bool.noConfusion h⟩
      · intro y ha hb
        exact ⟨fun _ => ha.1 rfl, fun _ => hb.2.1 rfl, fun h => Bool.noConfusion h⟩
  have c101 : ColimClosure bool3Cat U (true, false, true) := by
    refine ColimClosure.colim (pairDiagram bool3Cat (true, false, false) (false, false, true)) ?_ ?_
    · intro i
      cases i
      · exact ColimClosure.base h001
      · exact ColimClosure.base h100
    · refine bool3_join_colimit _ _ _ ?_ ?_ ?_
      · exact ⟨fun _ => rfl, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
      · exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun _ => rfl⟩
      · intro y ha hb
        exact ⟨fun _ => ha.1 rfl, fun h => Bool.noConfusion h, fun _ => hb.2.2 rfl⟩
  have c011 : ColimClosure bool3Cat U (false, true, true) := by
    refine ColimClosure.colim (pairDiagram bool3Cat (false, true, false) (false, false, true)) ?_ ?_
    · intro i
      cases i
      · exact ColimClosure.base h001
      · exact ColimClosure.base h010
    · refine bool3_join_colimit _ _ _ ?_ ?_ ?_
      · exact ⟨fun h => Bool.noConfusion h, fun _ => rfl, fun h => Bool.noConfusion h⟩
      · exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun _ => rfl⟩
      · intro y ha hb
        exact ⟨fun h => Bool.noConfusion h, fun _ => ha.2.1 rfl, fun _ => hb.2.2 rfl⟩
  have c111 : ColimClosure bool3Cat U (true, true, true) := by
    refine ColimClosure.colim (pairDiagram bool3Cat (true, true, false) (false, false, true)) ?_ ?_
    · intro i
      cases i
      · exact ColimClosure.base h001
      · exact c110
    · refine bool3_join_colimit _ _ _ ?_ ?_ ?_
      · exact ⟨fun _ => rfl, fun _ => rfl, fun h => Bool.noConfusion h⟩
      · exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun _ => rfl⟩
      · intro y ha hb
        exact ⟨fun _ => ha.1 rfl, fun _ => ha.2.1 rfl, fun _ => hb.2.2 rfl⟩
  intro x
  rcases x with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c
  · exact ColimClosure.base h000
  · exact ColimClosure.base h001
  · exact ColimClosure.base h010
  · exact c011
  · exact ColimClosure.base h100
  · exact c101
  · exact c110
  · exact c111

private theorem bool3OpenU_downward : IsDownwardClosed bool3Poset bool3OpenU := by
  intro x y hle hx hy
  exact hx ⟨hle.1 hy.1, hle.2.1 hy.2⟩

private theorem bool3OpenV_downward : IsDownwardClosed bool3Poset bool3OpenV := by
  intro x y hle hx hy
  exact hx ⟨hle.2.1 hy.1, hle.2.2 hy.2⟩

private theorem bool3OpenU_ne_V : bool3OpenU ≠ bool3OpenV := by
  intro h
  have hpt : bool3OpenU (true, true, false) = bool3OpenV (true, true, false) :=
    congrFun h (true, true, false)
  have hV : bool3OpenV (true, true, false) := by
    intro ⟨_, hfalse⟩
    exact Bool.noConfusion hfalse
  have hU : bool3OpenU (true, true, false) := hpt.symm ▸ hV
  exact hU ⟨rfl, rfl⟩

/-! ## Part 5: Negative Witness on `finSetCat` (`5` vs `6`) -/

private theorem finSet_colim_zero : IsColimit (emptyDiagram finSetCat) (0 : Nat) := by
  refine ⟨⟨fun a => PEmpty.elim a, fun f => PEmpty.elim f⟩, ?_⟩
  intro Y _
  refine ⟨Fin.elim0, fun a => PEmpty.elim a, ?_⟩
  intro v _
  funext i
  exact Fin.elim0 i

private def shiftDiagram (k : Nat) (hk : 0 < k) : Diagram parallelCat finSetCat where
  obj _ := k
  map {i j} f :=
    match i, j, f with
    | false, false, _ => id
    | true, true, _ => id
    | false, true, false => id
    | false, true, true => fun x : Fin k => ⟨(x.1 + 1) % k, Nat.mod_lt _ hk⟩
    | true, false, e => PEmpty.elim e
  map_id b := by
    cases b <;> rfl
  map_comp {i j l} g f := by
    cases i <;> cases j <;> cases l
    · rfl
    · cases g <;> rfl
    · exact PEmpty.elim g
    · cases f <;> rfl
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim g
    · rfl

private theorem finSet_colim_one (k : Nat) (hk : 0 < k) :
    IsColimit (shiftDiagram k hk) (1 : Nat) := by
  let coc : Cocone (shiftDiagram k hk) (1 : Nat) :=
    { leg := fun _ _ => ⟨0, Nat.zero_lt_one⟩
      comm := fun {i j} f => by
        cases i <;> cases j
        · rfl
        · cases f <;> rfl
        · exact PEmpty.elim f
        · rfl }
  refine ⟨coc, ?_⟩
  intro Y d
  have htf : d.leg true = d.leg false := d.comm (i := false) (j := true) false
  have hshift : ∀ x : Fin k, d.leg true ⟨(x.1 + 1) % k, Nat.mod_lt _ hk⟩ = d.leg true x := by
    intro x
    have hc := congrFun (d.comm (i := false) (j := true) true) x
    change d.leg true ⟨(x.1 + 1) % k, Nat.mod_lt _ hk⟩ = d.leg false x at hc
    rw [← htf] at hc
    exact hc
  have hconst : ∀ (m : Nat) (hm : m < k), d.leg true ⟨m, hm⟩ = d.leg true ⟨0, hk⟩ := by
    intro m
    induction m with
    | zero =>
      intro _
      rfl
    | succ m ih =>
      intro hm
      have hm' : m < k := Nat.lt_of_succ_lt hm
      have hmod : (m + 1) % k = m + 1 := Nat.mod_eq_of_lt hm
      have hstep := hshift ⟨m, hm'⟩
      have hfin : (⟨(m + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨m + 1, hm⟩ := Fin.ext hmod
      have hstep' : d.leg true ⟨m + 1, hm⟩ = d.leg true ⟨m, hm'⟩ :=
        (congrArg (d.leg true) hfin).symm.trans hstep
      exact hstep'.trans (ih hm')
  let u : Fin 1 → Fin Y := fun _ => d.leg true ⟨0, hk⟩
  refine ⟨u, ?_, ?_⟩
  · intro b
    cases b
    · funext x
      change d.leg true ⟨0, hk⟩ = d.leg false x
      rw [← htf]
      exact (hconst x.1 x.2).symm
    · funext x
      change d.leg true ⟨0, hk⟩ = d.leg true x
      exact (hconst x.1 x.2).symm
  · intro v hv
    funext j
    have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
    rw [hj]
    exact congrFun (hv true) ⟨0, hk⟩

private theorem finSet_colim_succ (n : Nat) :
    IsColimit (pairDiagram finSetCat n (1 : Nat)) (n + 1) := by
  let legT : Fin n → Fin (n + 1) := fun i => ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  let legF : Fin 1 → Fin (n + 1) := fun _ => ⟨n, Nat.lt_succ_self n⟩
  let coc : Cocone (pairDiagram finSetCat n (1 : Nat)) (n + 1) :=
    { leg := fun b => match b with
        | true => legT
        | false => legF
      comm := fun {i j} f => by
        cases f with
        | up h =>
          subst h
          cases i <;> rfl }
  refine ⟨coc, ?_⟩
  intro Y d
  let u : Fin (n + 1) → Fin Y := fun i =>
    if h : i.1 < n then d.leg true ⟨i.1, h⟩ else d.leg false ⟨0, Nat.zero_lt_one⟩
  refine ⟨u, ?_, ?_⟩
  · intro b
    cases b
    · funext j
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
      rw [hj]
      change (if h : n < n then d.leg true ⟨n, h⟩ else d.leg false ⟨0, Nat.zero_lt_one⟩) =
        d.leg false ⟨0, Nat.zero_lt_one⟩
      rw [dif_neg (Nat.lt_irrefl n)]
    · funext i
      have hi : i.1 < n := i.2
      change (if h : i.1 < n then d.leg true ⟨i.1, h⟩ else d.leg false ⟨0, Nat.zero_lt_one⟩) =
        d.leg true i
      rw [dif_pos hi]
  · intro v hv
    funext i
    change v i = if h : i.1 < n then d.leg true ⟨i.1, h⟩ else d.leg false ⟨0, Nat.zero_lt_one⟩
    by_cases h : i.1 < n
    · rw [dif_pos h]
      have hi : i = legT ⟨i.1, h⟩ := Fin.ext rfl
      exact (congrArg v hi).trans (congrFun (hv true) ⟨i.1, h⟩)
    · rw [dif_neg h]
      have hval : i.1 = n := Nat.le_antisymm (Nat.le_of_lt_succ i.2) (Nat.not_lt.mp h)
      have hi : i = legF ⟨0, Nat.zero_lt_one⟩ := Fin.ext hval
      exact (congrArg v hi).trans (congrFun (hv false) ⟨0, Nat.zero_lt_one⟩)

private theorem finSet_dense_singleton (k : Nat) (hk : 0 < k) :
    IsDense finSetCat (fun (n : Nat) => n = k) := by
  have h1 : ColimClosure finSetCat (fun (n : Nat) => n = k) (1 : Nat) :=
    ColimClosure.colim (shiftDiagram k hk) (fun _ => ColimClosure.base rfl) (finSet_colim_one k hk)
  intro n
  induction n with
  | zero =>
    exact ColimClosure.colim (emptyDiagram finSetCat) (fun a => PEmpty.elim a) finSet_colim_zero
  | succ m ih =>
    refine ColimClosure.colim (pairDiagram finSetCat m (1 : Nat)) ?_ (finSet_colim_succ m)
    intro b
    cases b
    · exact h1
    · exact ih

private theorem finSet_empty_closure_zero (P : finSetCat.Obj → Prop) (hP : ∀ m, ¬ P m)
    {n : finSetCat.Obj} (h : ColimClosure finSetCat P n) : n = (0 : Nat) := by
  induction h with
  | base hp =>
    exact False.elim (hP _ hp)
  | @colim _ D X _ hcolim ih =>
    rcases hcolim with ⟨_, hc⟩
    let d : Cocone D (0 : Nat) :=
      { leg := fun i x => Fin.elim0 (by rw [ih i] at x; exact x)
        comm := fun {i j} f => by
          funext x
          exact Fin.elim0 (by rw [ih i] at x; exact x) }
    rcases hc (0 : Nat) d with ⟨u, _, _⟩
    cases X with
    | zero => rfl
    | succ m => exact Fin.elim0 (u ⟨0, Nat.zero_lt_succ m⟩)

private theorem finSet_not_dense_empty (P : finSetCat.Obj → Prop) (hP : ∀ m, ¬ P m) :
    ¬ IsDense finSetCat P := by
  intro hd
  have h1 : (1 : Nat) = (0 : Nat) := finSet_empty_closure_zero P hP (hd (1 : Nat))
  exact Nat.noConfusion h1

end OMA.P_mo_340144

theorem OMA.solution : type_of% @OMA.S_mo_340144.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C
    exact ⟨OMA.P_mo_340144.colimOpen_true C, OMA.P_mo_340144.colimOpen_false C⟩
  · exact OMA.P_mo_340144.colimOpen_inter
  · exact OMA.P_mo_340144.dense_inter_open
  · exact OMA.P_mo_340144.poset_downwardClosed_open
  · have hUd : IsDense bool3Cat bool3OpenU :=
      OMA.P_mo_340144.bool3_dense_of_atoms bool3OpenU
        (fun ⟨h, _⟩ => Bool.noConfusion h)
        (fun ⟨_, h⟩ => Bool.noConfusion h)
        (fun ⟨h, _⟩ => Bool.noConfusion h)
        (fun ⟨h, _⟩ => Bool.noConfusion h)
    have hVd : IsDense bool3Cat bool3OpenV :=
      OMA.P_mo_340144.bool3_dense_of_atoms bool3OpenV
        (fun ⟨h, _⟩ => Bool.noConfusion h)
        (fun ⟨h, _⟩ => Bool.noConfusion h)
        (fun ⟨_, h⟩ => Bool.noConfusion h)
        (fun ⟨h, _⟩ => Bool.noConfusion h)
    have hUo : IsColimOpen bool3Cat bool3OpenU :=
      OMA.P_mo_340144.poset_downwardClosed_open bool3Poset bool3OpenU
        OMA.P_mo_340144.bool3OpenU_downward
    have hVo : IsColimOpen bool3Cat bool3OpenV :=
      OMA.P_mo_340144.poset_downwardClosed_open bool3Poset bool3OpenV
        OMA.P_mo_340144.bool3OpenV_downward
    refine ⟨OMA.P_mo_340144.bool3OpenU_ne_V,
      ⟨(true, true, true), fun h => h ⟨rfl, rfl⟩⟩,
      ⟨(true, true, true), fun h => h ⟨rfl, rfl⟩⟩,
      hUd, hUo, hVd, hVo,
      OMA.P_mo_340144.dense_inter_open bool3Cat bool3OpenU bool3OpenV hUd hVd hVo,
      OMA.P_mo_340144.colimOpen_inter bool3Cat bool3OpenU bool3OpenV hUo hVo⟩
  · have h5 : IsDense finSetCat (fun (n : Nat) => n = 5) :=
      OMA.P_mo_340144.finSet_dense_singleton 5 (by decide)
    have h6 : IsDense finSetCat (fun (n : Nat) => n = 6) :=
      OMA.P_mo_340144.finSet_dense_singleton 6 (by decide)
    have h56 : ¬ IsDense finSetCat (fun (n : Nat) => n = 5 ∧ n = 6) :=
      OMA.P_mo_340144.finSet_not_dense_empty _ (fun _ ⟨e5, e6⟩ => by rw [e5] at e6; cases e6)
    have h65 : ¬ IsDense finSetCat (fun (n : Nat) => n = 6 ∧ n = 5) :=
      OMA.P_mo_340144.finSet_not_dense_empty _ (fun _ ⟨e6, e5⟩ => by rw [e5] at e6; cases e6)
    refine ⟨h5, h6, h56, ?_, ?_⟩
    · intro h5o
      exact h65 (OMA.P_mo_340144.dense_inter_open finSetCat _ _ h6 h5 h5o)
    · intro h6o
      exact h56 (OMA.P_mo_340144.dense_inter_open finSetCat _ _ h5 h6 h6o)
