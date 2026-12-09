import OMAStatements.S_mo_345999

namespace OMA.P_mo_345999

open OMA.S_mo_345999

universe u v w

/-! ### Part 1: Whiskering characterization of local faithfulness -/

private lemma natTrans_eq_of_app {C : SmallCat.{u, v}} {D : SmallCat.{u', v'}}
    {F G : CatFunctor C D} {α β : NatTrans F G}
    (h : ∀ x, α.app x = β.app x) : α = β := by
  cases α
  cases β
  congr
  funext x
  exact h x

private lemma part1 (B : Bicat.{u, v, w}) (t : Biterminal B) :
    IsLocallyFaithful B t ↔
      ∀ {x y : B.Obj} {f g : B.Hom x y} (α β : B.TwoCell f g),
        (∀ p : B.Hom t.term x, B.hcomp2 α (B.id2 p) = B.hcomp2 β (B.id2 p)) → α = β := by
  constructor
  · intro hF x y f g α β h
    apply hF x y α β
    apply natTrans_eq_of_app
    intro p
    exact h p
  · intro hW x y f g α β h
    apply hW α β
    intro p
    exact congrArg (fun η => η.app p) h

/-! ### Part 2: Structural hierarchy of strong well-pointedness -/

private lemma part2 (B : Bicat.{u, v, w}) (t : Biterminal B)
    (hS : IsStronglyWellPointed B t) :
    IsLocallyFaithful B t ∧ IsLocallyConservative B t ∧ IsOneCellWellPointed B t := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    exact (hS x y).1
  · intro x y f g α ⟨η, hη1, hη2⟩
    rcases (hS x y).2 η with ⟨β, hβ⟩
    have hβ' : whiskerPoints B t β = η := hβ
    refine ⟨β, ?_, ?_⟩
    · apply (hS x y).1
      have hmc := (pointsActionFunctor B t x y).map_comp β α
      have hmi := (pointsActionFunctor B t x y).map_id f
      change whiskerPoints B t (B.vcomp β α) = NatTrans.vcomp (whiskerPoints B t β) (whiskerPoints B t α) at hmc
      change whiskerPoints B t (B.id2 f) = NatTrans.id (postCompPoints B t f) at hmi
      change whiskerPoints B t (B.vcomp β α) = whiskerPoints B t (B.id2 f)
      rw [hmc, hmi, hβ', hη1]
    · apply (hS x y).1
      have hmc := (pointsActionFunctor B t x y).map_comp α β
      have hmi := (pointsActionFunctor B t x y).map_id g
      change whiskerPoints B t (B.vcomp α β) = NatTrans.vcomp (whiskerPoints B t α) (whiskerPoints B t β) at hmc
      change whiskerPoints B t (B.id2 g) = NatTrans.id (postCompPoints B t g) at hmi
      change whiskerPoints B t (B.vcomp α β) = whiskerPoints B t (B.id2 g)
      rw [hmc, hmi, hβ', hη2]
  · intro x y f g ⟨iso⟩
    rcases (hS x y).2 iso.hom with ⟨α, hα⟩
    rcases (hS x y).2 iso.inv with ⟨β, hβ⟩
    have hα' : whiskerPoints B t α = iso.hom := hα
    have hβ' : whiskerPoints B t β = iso.inv := hβ
    have hβα : B.vcomp β α = B.id2 f := by
      apply (hS x y).1
      have hmc := (pointsActionFunctor B t x y).map_comp β α
      have hmi := (pointsActionFunctor B t x y).map_id f
      change whiskerPoints B t (B.vcomp β α) = NatTrans.vcomp (whiskerPoints B t β) (whiskerPoints B t α) at hmc
      change whiskerPoints B t (B.id2 f) = NatTrans.id (postCompPoints B t f) at hmi
      change whiskerPoints B t (B.vcomp β α) = whiskerPoints B t (B.id2 f)
      rw [hmc, hmi, hβ', hα']
      apply natTrans_eq_of_app
      intro p
      exact iso.inv_hom_id p
    have hαβ : B.vcomp α β = B.id2 g := by
      apply (hS x y).1
      have hmc := (pointsActionFunctor B t x y).map_comp α β
      have hmi := (pointsActionFunctor B t x y).map_id g
      change whiskerPoints B t (B.vcomp α β) = NatTrans.vcomp (whiskerPoints B t α) (whiskerPoints B t β) at hmc
      change whiskerPoints B t (B.id2 g) = NatTrans.id (postCompPoints B t g) at hmi
      change whiskerPoints B t (B.vcomp α β) = whiskerPoints B t (B.id2 g)
      rw [hmc, hmi, hα', hβ']
      apply natTrans_eq_of_app
      intro p
      exact iso.hom_inv_id p
    exact ⟨{ hom := α, inv := β, inv_hom_id := hβα, hom_inv_id := hαβ }⟩

/-! ### Part 3: Exact 1-categorical reduction on locally discrete bicategories -/

private lemma part3 (C : SmallCat.{u, v}) (t : HasTerminal C) :
    IsLocallyFaithful (DiscBicat C) (DiscBiterminal C t) ∧
    (IsOneCellWellPointed (DiscBicat C) (DiscBiterminal C t) ↔ IsOneCatWellPointed C t) ∧
    (IsStronglyWellPointed (DiscBicat C) (DiscBiterminal C t) ↔ IsOneCatWellPointed C t) := by
  have hLF : IsLocallyFaithful (DiscBicat C) (DiscBiterminal C t) := by
    intro x y f g α β _
    cases α
    cases β
    rfl
  have hOneCell : IsOneCellWellPointed (DiscBicat C) (DiscBiterminal C t) ↔ IsOneCatWellPointed C t := by
    constructor
    · intro hWP x y f g hp
      have hIso : Nonempty (NatIso (postCompPoints (DiscBicat C) (DiscBiterminal C t) f)
          (postCompPoints (DiscBicat C) (DiscBiterminal C t) g)) :=
        ⟨{ hom := { app := fun p => ⟨hp p⟩, naturality := fun _ => rfl }
           inv := { app := fun p => ⟨(hp p).symm⟩, naturality := fun _ => rfl }
           inv_hom_id := fun _ => rfl
           hom_inv_id := fun _ => rfl }⟩
      rcases hWP f g hIso with ⟨iso⟩
      exact iso.hom.down
    · intro hWP x y f g ⟨iso⟩
      have hfg : f = g := hWP f g (fun p => (iso.hom.app p).down)
      exact ⟨{ hom := ⟨hfg⟩, inv := ⟨hfg.symm⟩, inv_hom_id := rfl, hom_inv_id := rfl }⟩
  have hStrong : IsStronglyWellPointed (DiscBicat C) (DiscBiterminal C t) ↔ IsOneCatWellPointed C t := by
    constructor
    · intro hS
      exact hOneCell.mp (part2 (DiscBicat C) (DiscBiterminal C t) hS).2.2
    · intro hWP x y
      refine ⟨hLF x y, ?_⟩
      intro f g η
      have hfg : f = g := hWP f g (fun p => (η.app p).down)
      refine ⟨⟨hfg⟩, ?_⟩
      apply natTrans_eq_of_app
      intro p
      rfl
  exact ⟨hLF, hOneCell, hStrong⟩

/-! ### Part 4: Canonical positive witness `Cat` is strongly well-pointed -/

private def constTermFunctor (A : SmallCat.{0, 0}) : CatFunctor A TerminalCat where
  obj := fun _ => PUnit.unit
  map := fun _ => PUnit.unit
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def catBiterminal : Biterminal CatBicat where
  term := TerminalCat
  equivTerminal := fun A =>
    { toFun :=
        { obj := fun _ => PUnit.unit
          map := fun _ => PUnit.unit
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }
      invFun :=
        { obj := fun _ => constTermFunctor A
          map := fun _ => NatTrans.id (constTermFunctor A)
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }
      unitIso :=
        { hom :=
            { app := fun _ => { app := fun _ => PUnit.unit, naturality := fun _ => rfl }
              naturality := fun _ => rfl }
          inv :=
            { app := fun _ => { app := fun _ => PUnit.unit, naturality := fun _ => rfl }
              naturality := fun _ => rfl }
          inv_hom_id := fun _ => rfl
          hom_inv_id := fun _ => rfl }
      counitIso :=
        { hom := { app := fun _ => PUnit.unit, naturality := fun _ => rfl }
          inv := { app := fun _ => PUnit.unit, naturality := fun _ => rfl }
          inv_hom_id := fun _ => rfl
          hom_inv_id := fun _ => rfl } }

private def ptOfObj {A : SmallCat.{0, 0}} (a : A.Obj) : CatFunctor TerminalCat A where
  obj := fun _ => a
  map := fun _ => A.id a
  map_id := fun _ => rfl
  map_comp := fun _ _ => (A.id_left (A.id a)).symm

private def ptOfHom {A : SmallCat.{0, 0}} {a a' : A.Obj} (u : A.Hom a a') :
    NatTrans (ptOfObj a) (ptOfObj a') where
  app := fun _ => u
  naturality := fun _ => by
    change A.comp (A.id a') u = A.comp u (A.id a)
    rw [A.id_left, A.id_right]

private def ptFromObjIso {A : SmallCat.{0, 0}} (p : CatFunctor TerminalCat A) :
    NatTrans (ptOfObj (p.obj PUnit.unit)) p where
  app := fun x =>
    match x with
    | PUnit.unit => A.id (p.obj PUnit.unit)
  naturality := fun {x y} f => by
    cases x
    cases y
    cases f
    change A.comp (p.map (TerminalCat.id PUnit.unit)) (A.id (p.obj PUnit.unit)) =
      A.comp (A.id (p.obj PUnit.unit)) (A.id (p.obj PUnit.unit))
    erw [p.map_id]

private lemma cat_strongly_well_pointed : IsStronglyWellPointed CatBicat catBiterminal := by
  intro A B
  constructor
  · intro F G α β h
    apply natTrans_eq_of_app
    intro a
    have hpt := congrArg (fun η => (η.app (ptOfObj a)).app PUnit.unit) h
    change B.comp (α.app a) (F.map (A.id a)) = B.comp (β.app a) (F.map (A.id a)) at hpt
    rw [F.map_id, B.id_right, B.id_right] at hpt
    exact hpt
  · intro F G η
    let α : NatTrans F G :=
      { app := fun a => (η.app (ptOfObj a)).app PUnit.unit
        naturality := fun {a a'} u => by
          have hnat := congrArg (fun τ => τ.app PUnit.unit) (η.naturality (ptOfHom u))
          change B.comp (B.comp (B.id (G.obj a')) (G.map u)) ((η.app (ptOfObj a)).app PUnit.unit) =
            B.comp ((η.app (ptOfObj a')).app PUnit.unit) (B.comp (B.id (F.obj a')) (F.map u)) at hnat
          erw [B.id_left, B.id_left] at hnat
          exact hnat }
    refine ⟨α, ?_⟩
    apply natTrans_eq_of_app
    intro p
    apply natTrans_eq_of_app
    intro u
    cases u
    have hnat := congrArg (fun τ => τ.app PUnit.unit) (η.naturality (ptFromObjIso p))
    change B.comp (B.comp (B.id (G.obj (p.obj PUnit.unit))) (G.map (A.id (p.obj PUnit.unit))))
        ((η.app (ptOfObj (p.obj PUnit.unit))).app PUnit.unit) =
      B.comp ((η.app p).app PUnit.unit)
        (B.comp (B.id (F.obj (p.obj PUnit.unit))) (F.map (A.id (p.obj PUnit.unit)))) at hnat
    erw [G.map_id, F.map_id, B.id_left, B.id_left, B.id_left, B.id_right] at hnat
    change B.comp ((η.app (ptOfObj (p.obj PUnit.unit))).app PUnit.unit)
        (F.map (A.id (p.obj PUnit.unit))) = (η.app p).app PUnit.unit
    erw [F.map_id, B.id_right]
    exact hnat

/-! ### Part 5: Strict separation witness A (locally faithful & conservative, not 1-cell or strongly well-pointed) -/

private def OneCatFailHom : Bool → Bool → Type 0
  | false, false => PUnit
  | true, false => PUnit
  | false, true => PEmpty
  | true, true => Bool

private def OneCatFailId : (x : Bool) → OneCatFailHom x x
  | false => PUnit.unit
  | true => false

private def OneCatFailComp : {x y z : Bool} → OneCatFailHom y z → OneCatFailHom x y → OneCatFailHom x z
  | false, false, false, _, _ => PUnit.unit
  | true, false, false, _, _ => PUnit.unit
  | true, true, false, _, _ => PUnit.unit
  | false, true, false, _, p => p.elim
  | false, false, true, p, _ => p.elim
  | true, false, true, p, _ => p.elim
  | false, true, true, _, p => p.elim
  | true, true, true, g, f => xor g f

private def OneCatFail : SmallCat.{0, 0} where
  Obj := Bool
  Hom := OneCatFailHom
  id := OneCatFailId
  comp := OneCatFailComp
  id_left := fun {x y} f => by
    cases x <;> cases y <;> first | rfl | exact f.elim | (cases f <;> rfl)
  id_right := fun {x y} f => by
    cases x <;> cases y <;> first | rfl | exact f.elim | (cases f <;> rfl)
  assoc := fun {w x y z} h g f => by
    cases w <;> cases x <;> cases y <;> cases z <;>
      first | rfl | exact f.elim | exact g.elim | exact h.elim |
        (cases h <;> cases g <;> cases f <;> rfl)

private def OneCatFailTerm : HasTerminal OneCatFail where
  term := false
  toTerm := fun x =>
    match x with
    | false => PUnit.unit
    | true => PUnit.unit
  toTerm_unique := fun {x} f => by
    cases x <;> cases f <;> rfl

private lemma oneCatFail_not_wp : ¬ IsOneCatWellPointed OneCatFail OneCatFailTerm := by
  intro hWP
  have hEq : (false : OneCatFail.Hom true true) = (true : OneCatFail.Hom true true) :=
    hWP (x := true) (y := true) false true (fun p => p.elim)
  exact Bool.false_ne_true hEq

private lemma part5 :
    ∃ (B : Bicat.{0, 0, 0}) (t : Biterminal B),
      IsLocallyFaithful B t ∧ IsLocallyConservative B t ∧
      ¬ IsOneCellWellPointed B t ∧ ¬ IsStronglyWellPointed B t := by
  refine ⟨DiscBicat OneCatFail, DiscBiterminal OneCatFail OneCatFailTerm, ?_, ?_, ?_, ?_⟩
  · exact (part3 OneCatFail OneCatFailTerm).1
  · intro x y f g α _
    exact ⟨⟨α.down.symm⟩, rfl, rfl⟩
  · intro h
    exact oneCatFail_not_wp ((part3 OneCatFail OneCatFailTerm).2.1.mp h)
  · intro h
    exact oneCatFail_not_wp ((part3 OneCatFail OneCatFailTerm).2.2.mp h)

/-! ### Part 6: Strict separation witness B (fails even local faithfulness) -/

private def Z2Hom : Bool → Bool → Type 0
  | false, false => PUnit
  | true, false => PUnit
  | false, true => PEmpty
  | true, true => PUnit

private def Z2TwoCellBase : Bool → Bool → Type 0
  | true, true => Bool
  | false, false => PUnit
  | true, false => PUnit
  | false, true => PUnit

private def Z2Id2Base : (a b : Bool) → Z2TwoCellBase a b
  | true, true => false
  | false, false => PUnit.unit
  | true, false => PUnit.unit
  | false, true => PUnit.unit

private def Z2TwoCell : {a b : Bool} → Z2Hom a b → Z2Hom a b → Type 0 :=
  fun {a b} _ _ => Z2TwoCellBase a b

private def Z2Id2 : {a b : Bool} → (f : Z2Hom a b) → Z2TwoCell f f :=
  fun {a b} _ => Z2Id2Base a b

private def Z2VComp : {a b : Bool} → {f g h : Z2Hom a b} →
    Z2TwoCell g h → Z2TwoCell f g → Z2TwoCell f h
  | true, true, _, _, _, β, α => xor β α
  | false, false, _, _, _, _, _ => PUnit.unit
  | true, false, _, _, _, _, _ => PUnit.unit
  | false, true, _, _, _, _, _ => PUnit.unit

private def Z2Id1 : (a : Bool) → Z2Hom a a
  | false => PUnit.unit
  | true => PUnit.unit

private def Z2HComp : {a b c : Bool} → Z2Hom b c → Z2Hom a b → Z2Hom a c
  | false, false, false, _, _ => PUnit.unit
  | true, false, false, _, _ => PUnit.unit
  | true, true, false, _, _ => PUnit.unit
  | false, true, false, _, p => p.elim
  | false, false, true, p, _ => p.elim
  | true, false, true, p, _ => p.elim
  | false, true, true, _, p => p.elim
  | true, true, true, _, _ => PUnit.unit

private def Z2HComp2 : {a b c : Bool} → {g g' : Z2Hom b c} → {f f' : Z2Hom a b} →
    Z2TwoCell g g' → Z2TwoCell f f' → Z2TwoCell (Z2HComp g f) (Z2HComp g' f')
  | true, true, true, _, _, _, _, β, α => xor β α
  | false, false, false, _, _, _, _, _, _ => PUnit.unit
  | true, false, false, _, _, _, _, _, _ => PUnit.unit
  | true, true, false, _, _, _, _, _, _ => PUnit.unit
  | false, true, false, _, _, f, _, _, _ => f.elim
  | false, false, true, g, _, _, _, _, _ => g.elim
  | true, false, true, g, _, _, _, _, _ => g.elim
  | false, true, true, _, _, f, _, _, _ => f.elim

private def BicatZ2 : Bicat.{0, 0, 0} where
  Obj := Bool
  Hom := Z2Hom
  TwoCell := Z2TwoCell
  id2 := Z2Id2
  vcomp := Z2VComp
  vcomp_id_left := fun {a b} {f g} α => by
    cases a <;> cases b <;> first | rfl | (cases α <;> rfl)
  vcomp_id_right := fun {a b} {f g} α => by
    cases a <;> cases b <;> first | rfl | (cases α <;> rfl)
  vcomp_assoc := fun {a b} {f g h k} γ β α => by
    cases a <;> cases b <;> first | rfl | (cases γ <;> cases β <;> cases α <;> rfl)
  id1 := Z2Id1
  hcomp := Z2HComp
  hcomp2 := Z2HComp2
  hcomp2_id := fun {a b c} g f => by
    cases a <;> cases b <;> cases c <;> first | rfl | exact f.elim | exact g.elim
  interchange := fun {a b c} {g g' g''} {f f' f''} β₂ β₁ α₂ α₁ => by
    cases a <;> cases b <;> cases c <;>
      first | rfl | exact f.elim | exact g.elim |
        (cases β₂ <;> cases β₁ <;> cases α₂ <;> cases α₁ <;> rfl)
  assocIso := fun {a b c d} _ _ _ =>
    { hom := Z2Id2Base a d
      inv := Z2Id2Base a d
      inv_hom_id := by cases a <;> cases d <;> rfl
      hom_inv_id := by cases a <;> cases d <;> rfl }
  assoc_nat := fun {a b c d} {h h'} {g g'} {f f'} γ β α => by
    cases a <;> cases d
    · rfl
    · rfl
    · rfl
    · cases b <;> cases c
      · exact h.elim
      · exact g.elim
      · exact h.elim
      · cases γ <;> cases β <;> cases α <;> rfl
  leftUnitor := fun {a b} _ =>
    { hom := Z2Id2Base a b
      inv := Z2Id2Base a b
      inv_hom_id := by cases a <;> cases b <;> rfl
      hom_inv_id := by cases a <;> cases b <;> rfl }
  leftUnitor_nat := fun {a b} {f f'} α => by
    cases a <;> cases b <;> first | rfl | (cases α <;> rfl)
  rightUnitor := fun {a b} _ =>
    { hom := Z2Id2Base a b
      inv := Z2Id2Base a b
      inv_hom_id := by cases a <;> cases b <;> rfl
      hom_inv_id := by cases a <;> cases b <;> rfl }
  rightUnitor_nat := fun {a b} {f f'} α => by
    cases a <;> cases b <;> first | rfl | (cases α <;> rfl)
  pentagon := fun {a b c d e} k h g f => by
    cases a <;> cases e
    · rfl
    · rfl
    · rfl
    · cases b <;> cases c <;> cases d
      · exact k.elim
      · exact h.elim
      · exact g.elim
      · exact g.elim
      · exact k.elim
      · exact h.elim
      · exact k.elim
      · rfl
  triangle := fun {a b c} g f => by
    cases a <;> cases b <;> cases c <;> first | rfl | exact f.elim | exact g.elim

private def BicatZ2Term : Biterminal BicatZ2 where
  term := false
  equivTerminal := fun b =>
    { toFun :=
        { obj := fun _ => PUnit.unit
          map := fun _ => PUnit.unit
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }
      invFun :=
        { obj := fun _ =>
            match b with
            | false => PUnit.unit
            | true => PUnit.unit
          map := fun _ =>
            match b with
            | false => PUnit.unit
            | true => PUnit.unit
          map_id := fun _ => by cases b <;> rfl
          map_comp := fun _ _ => by cases b <;> rfl }
      unitIso :=
        { hom :=
            { app := fun _ => by cases b <;> exact PUnit.unit
              naturality := fun _ => by cases b <;> rfl }
          inv :=
            { app := fun _ => by cases b <;> exact PUnit.unit
              naturality := fun _ => by cases b <;> rfl }
          inv_hom_id := fun _ => by cases b <;> rfl
          hom_inv_id := fun _ => by cases b <;> rfl }
      counitIso :=
        { hom := { app := fun _ => PUnit.unit, naturality := fun _ => rfl }
          inv := { app := fun _ => PUnit.unit, naturality := fun _ => rfl }
          inv_hom_id := fun _ => rfl
          hom_inv_id := fun _ => rfl } }

private lemma part6 :
    ∃ (B : Bicat.{0, 0, 0}) (t : Biterminal B),
      ¬ IsLocallyFaithful B t ∧ ¬ IsStronglyWellPointed B t := by
  have hNotLF : ¬ IsLocallyFaithful BicatZ2 BicatZ2Term := by
    intro hLF
    have hEq : (false : BicatZ2.TwoCell (a := true) (b := true) PUnit.unit PUnit.unit) =
        (true : BicatZ2.TwoCell (a := true) (b := true) PUnit.unit PUnit.unit) :=
      (part1 BicatZ2 BicatZ2Term).mp hLF (x := true) (y := true)
        (f := PUnit.unit) (g := PUnit.unit) false true (fun p => p.elim)
    exact Bool.false_ne_true hEq
  refine ⟨BicatZ2, BicatZ2Term, hNotLF, ?_⟩
  intro hS
  exact hNotLF (part2 BicatZ2 BicatZ2Term hS).1

end OMA.P_mo_345999

open OMA.S_mo_345999 OMA.P_mo_345999 in
theorem OMA.solution : type_of% @OMA.S_mo_345999.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact part1
  · exact part2
  · exact part3
  · exact ⟨catBiterminal, cat_strongly_well_pointed⟩
  · exact part5
  · exact part6
