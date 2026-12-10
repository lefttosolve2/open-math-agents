import OMAStatements.S_mo_402818

open OMA.S_mo_402818

/-! ### Part 1a: Groupoid with zero object collapses -/

private theorem groupoid_zero_collapse (S : SymMonWithZero) (hg : IsGroupoid S.C)
    (X : S.C.Obj) : AreIso S.C X S.zero := by
  rcases S.isZero.2 X with ⟨f, _, _⟩
  rcases hg f with ⟨g, hfg, hgf⟩
  exact ⟨⟨f, g, hfg, hgf⟩⟩

/-! ### Part 1b: Non-groupoid `SymMonWithZero` witness (`{0, 1}` with `1 ⊗ 1 = 1` and `0` absorbing) -/

private def ZeroOneHom : Bool → Bool → Type
  | false, _ => Unit
  | true, false => Unit
  | true, true => Bool

private def zeroOneId : ∀ b : Bool, ZeroOneHom b b
  | false => ()
  | true => true

private def zeroOneComp : ∀ {a b c : Bool}, ZeroOneHom a b → ZeroOneHom b c → ZeroOneHom a c
  | false, _, _, _, _ => ()
  | true, _, false, _, _ => ()
  | true, false, true, _, _ => false
  | true, true, true, f, g => f && g

private theorem zeroOne_id_comp :
    ∀ {a b : Bool} (f : ZeroOneHom a b), zeroOneComp (zeroOneId a) f = f
  | false, _, () => rfl
  | true, false, () => rfl
  | true, true, false => rfl
  | true, true, true => rfl

private theorem zeroOne_comp_id :
    ∀ {a b : Bool} (f : ZeroOneHom a b), zeroOneComp f (zeroOneId b) = f
  | false, _, () => rfl
  | true, false, () => rfl
  | true, true, false => rfl
  | true, true, true => rfl

private theorem zeroOne_comp_assoc :
    ∀ {w x y z : Bool} (f : ZeroOneHom w x) (g : ZeroOneHom x y) (h : ZeroOneHom y z),
      zeroOneComp (zeroOneComp f g) h = zeroOneComp f (zeroOneComp g h)
  | false, _, _, _, _, _, _ => rfl
  | true, _, _, false, _, _, _ => rfl
  | true, false, false, true, _, _, _ => rfl
  | true, false, true, true, _, g, h => by cases g <;> cases h <;> rfl
  | true, true, false, true, f, _, _ => by cases f <;> rfl
  | true, true, true, true, f, g, h => by cases f <;> cases g <;> cases h <;> rfl

private def zeroOneCat : SmallCat where
  Obj := Bool
  Hom := ZeroOneHom
  id := zeroOneId
  comp := zeroOneComp
  id_comp := zeroOne_id_comp
  comp_id := zeroOne_comp_id
  comp_assoc := zeroOne_comp_assoc

private def zeroOneOpHom :
    ∀ {x₁ y₁ x₂ y₂ : Bool},
      ZeroOneHom x₁ y₁ → ZeroOneHom x₂ y₂ → ZeroOneHom (x₁ && x₂) (y₁ && y₂)
  | false, _, _, _, _, _ => ()
  | true, _, false, _, _, _ => ()
  | true, false, true, _, _, _ => ()
  | true, true, true, false, _, _ => ()
  | true, true, true, true, f₁, f₂ => f₁ && f₂

private theorem zeroOneOpHom_id (x y : Bool) :
    zeroOneOpHom (zeroOneId x) (zeroOneId y) = zeroOneId (x && y) := by
  cases x <;> cases y <;> rfl

private theorem zeroOneOpHom_comp
    {x₁ y₁ z₁ x₂ y₂ z₂ : Bool}
    (f₁ : ZeroOneHom x₁ y₁) (g₁ : ZeroOneHom y₁ z₁)
    (f₂ : ZeroOneHom x₂ y₂) (g₂ : ZeroOneHom y₂ z₂) :
    zeroOneOpHom (zeroOneComp f₁ g₁) (zeroOneComp f₂ g₂) =
      zeroOneComp (zeroOneOpHom f₁ f₂) (zeroOneOpHom g₁ g₂) := by
  cases x₁ <;> cases y₁ <;> cases z₁ <;> cases x₂ <;> cases y₂ <;> cases z₂ <;>
    try rfl
  all_goals (cases f₁ <;> cases g₁ <;> cases f₂ <;> cases g₂ <;> rfl)

private def boolEqIso {a b : Bool} (h : a = b) : CatIso zeroOneCat a b :=
  h ▸ ⟨zeroOneId a, zeroOneId a, zeroOne_id_comp (zeroOneId a), zeroOne_id_comp (zeroOneId a)⟩

private def zeroOneSymMon : SymMonStructure zeroOneCat where
  op := and
  opHom := zeroOneOpHom
  opHom_id := zeroOneOpHom_id
  opHom_comp := zeroOneOpHom_comp
  unit := true
  assoc x y z := boolEqIso (by cases x <;> cases y <;> cases z <;> rfl)
  leftUnit x := boolEqIso (by cases x <;> rfl)
  rightUnit x := boolEqIso (by cases x <;> rfl)
  braid x y := boolEqIso (by cases x <;> cases y <;> rfl)

private def zeroOneWithZero : SymMonWithZero where
  C := zeroOneCat
  M := zeroOneSymMon
  zero := false
  isZero :=
    ⟨fun x => match x with
      | false => ⟨(), trivial, fun y _ => by cases y; rfl⟩
      | true => ⟨(), trivial, fun y _ => by cases y; rfl⟩,
     fun x => match x with
      | false => ⟨(), trivial, fun y _ => by cases y; rfl⟩
      | true => ⟨(), trivial, fun y _ => by cases y; rfl⟩⟩
  absorbLeft x := boolEqIso (by cases x <;> rfl)
  absorbRight x := boolEqIso (by cases x <;> rfl)

/-! ### Part 2: Rig-category decategorification modulo `AreIso` -/

private theorem iso_refl (C : SmallCat) (X : C.Obj) : AreIso C X X :=
  ⟨⟨C.id X, C.id X, C.id_comp (C.id X), C.id_comp (C.id X)⟩⟩

private theorem iso_symm (C : SmallCat) {X Y : C.Obj} (h : AreIso C X Y) : AreIso C Y X := by
  rcases h with ⟨e⟩
  exact ⟨⟨e.inv, e.hom, e.inv_hom, e.hom_inv⟩⟩

private theorem iso_trans (C : SmallCat) {X Y Z : C.Obj}
    (h1 : AreIso C X Y) (h2 : AreIso C Y Z) : AreIso C X Z := by
  rcases h1 with ⟨e1⟩
  rcases h2 with ⟨e2⟩
  refine ⟨⟨C.comp e1.hom e2.hom, C.comp e2.inv e1.inv, ?_, ?_⟩⟩
  · rw [C.comp_assoc, ← C.comp_assoc e2.hom e2.inv e1.inv, e2.hom_inv, C.id_comp, e1.hom_inv]
  · rw [C.comp_assoc, ← C.comp_assoc e1.inv e1.hom e2.hom, e1.inv_hom, C.id_comp, e2.inv_hom]

private theorem symMon_op_congr {C : SmallCat} (M : SymMonStructure C)
    {X₁ Y₁ X₂ Y₂ : C.Obj} (h1 : AreIso C X₁ Y₁) (h2 : AreIso C X₂ Y₂) :
    AreIso C (M.op X₁ X₂) (M.op Y₁ Y₂) := by
  rcases h1 with ⟨e1⟩
  rcases h2 with ⟨e2⟩
  refine ⟨⟨M.opHom e1.hom e2.hom, M.opHom e1.inv e2.inv, ?_, ?_⟩⟩
  · rw [← M.opHom_comp, e1.hom_inv, e2.hom_inv, M.opHom_id]
  · rw [← M.opHom_comp, e1.inv_hom, e2.inv_hom, M.opHom_id]

private theorem rig_decategorifies (R : RigCategory) :
    (∀ X, AreIso R.C X X) ∧
    (∀ {X Y}, AreIso R.C X Y → AreIso R.C Y X) ∧
    (∀ {X Y Z}, AreIso R.C X Y → AreIso R.C Y Z → AreIso R.C X Z) ∧
    (∀ {X₁ Y₁ X₂ Y₂}, AreIso R.C X₁ Y₁ → AreIso R.C X₂ Y₂ →
      AreIso R.C (R.addM.op X₁ X₂) (R.addM.op Y₁ Y₂) ∧
      AreIso R.C (R.mulM.op X₁ X₂) (R.mulM.op Y₁ Y₂)) ∧
    (∀ A B C', AreIso R.C (R.addM.op (R.addM.op A B) C') (R.addM.op A (R.addM.op B C'))) ∧
    (∀ A B, AreIso R.C (R.addM.op A B) (R.addM.op B A)) ∧
    (∀ A, AreIso R.C (R.addM.op R.addM.unit A) A) ∧
    (∀ A B C', AreIso R.C (R.mulM.op (R.mulM.op A B) C') (R.mulM.op A (R.mulM.op B C'))) ∧
    (∀ A B, AreIso R.C (R.mulM.op A B) (R.mulM.op B A)) ∧
    (∀ A, AreIso R.C (R.mulM.op R.mulM.unit A) A) ∧
    (∀ A B C', AreIso R.C (R.mulM.op A (R.addM.op B C'))
      (R.addM.op (R.mulM.op A B) (R.mulM.op A C'))) ∧
    (∀ A, AreIso R.C (R.mulM.op R.addM.unit A) R.addM.unit) :=
  ⟨iso_refl R.C,
   fun h => iso_symm R.C h,
   fun h1 h2 => iso_trans R.C h1 h2,
   fun h1 h2 => ⟨symMon_op_congr R.addM h1 h2, symMon_op_congr R.mulM h1 h2⟩,
   fun A B C' => ⟨R.addM.assoc A B C'⟩,
   fun A B => ⟨R.addM.braid A B⟩,
   fun A => ⟨R.addM.leftUnit A⟩,
   fun A B C' => ⟨R.mulM.assoc A B C'⟩,
   fun A B => ⟨R.mulM.braid A B⟩,
   fun A => ⟨R.mulM.leftUnit A⟩,
   fun A B C' => ⟨R.distLeft A B C'⟩,
   fun A => ⟨R.absorbLeft A⟩⟩

/-! ### Part 3: Discrete `ℤ` (`RingCategory`) vs Discrete `ℕ` (`RigCategory`) -/

private def discreteCat (α : Type) : SmallCat where
  Obj := α
  Hom a b := PLift (a = b)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

private def discIso {α : Type} {a b : α} (h : a = b) : CatIso (discreteCat α) a b :=
  ⟨⟨h⟩, ⟨h.symm⟩, rfl, rfl⟩

private def zRingCat : RingCategory where
  C := discreteCat Int
  addM :=
    { op := Int.add
      opHom := fun f g => ⟨congrArg₂ Int.add f.down g.down⟩
      opHom_id := fun _ _ => rfl
      opHom_comp := fun _ _ _ _ => rfl
      unit := (0 : Int)
      assoc := fun a b c => discIso (Int.add_assoc a b c)
      leftUnit := fun a => discIso (Int.zero_add a)
      rightUnit := fun a => discIso (Int.add_zero a)
      braid := fun a b => discIso (Int.add_comm a b) }
  mulM :=
    { op := Int.mul
      opHom := fun f g => ⟨congrArg₂ Int.mul f.down g.down⟩
      opHom_id := fun _ _ => rfl
      opHom_comp := fun _ _ _ _ => rfl
      unit := (1 : Int)
      assoc := fun a b c => discIso (Int.mul_assoc a b c)
      leftUnit := fun a => discIso (Int.one_mul a)
      rightUnit := fun a => discIso (Int.mul_one a)
      braid := fun a b => discIso (Int.mul_comm a b) }
  distLeft := fun a b c => discIso (Int.mul_add a b c)
  distRight := fun a b c => discIso (Int.add_mul a b c)
  absorbLeft := fun a => discIso (Int.zero_mul a)
  absorbRight := fun a => discIso (Int.mul_zero a)
  neg := Int.neg
  add_neg := fun a => discIso (Int.add_right_neg a)

private def natRigCat : RigCategory where
  C := discreteCat Nat
  addM :=
    { op := Nat.add
      opHom := fun f g => ⟨congrArg₂ Nat.add f.down g.down⟩
      opHom_id := fun _ _ => rfl
      opHom_comp := fun _ _ _ _ => rfl
      unit := (0 : Nat)
      assoc := fun a b c => discIso (Nat.add_assoc a b c)
      leftUnit := fun a => discIso (Nat.zero_add a)
      rightUnit := fun a => discIso (Nat.add_zero a)
      braid := fun a b => discIso (Nat.add_comm a b) }
  mulM :=
    { op := Nat.mul
      opHom := fun f g => ⟨congrArg₂ Nat.mul f.down g.down⟩
      opHom_id := fun _ _ => rfl
      opHom_comp := fun _ _ _ _ => rfl
      unit := (1 : Nat)
      assoc := fun a b c => discIso (Nat.mul_assoc a b c)
      leftUnit := fun a => discIso (Nat.one_mul a)
      rightUnit := fun a => discIso (Nat.mul_one a)
      braid := fun a b => discIso (Nat.mul_comm a b) }
  distLeft := fun a b c => discIso (Nat.mul_add a b c)
  distRight := fun a b c => discIso (Nat.add_mul a b c)
  absorbLeft := fun a => discIso (Nat.zero_mul a)
  absorbRight := fun a => discIso (Nat.mul_zero a)

/-! ### Main theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_402818.main := by
  refine ⟨groupoid_zero_collapse, ?_, rig_decategorifies, ?_, ?_, ?_⟩
  -- (1b) Non-groupoid SymMonWithZero witness
  · refine ⟨zeroOneWithZero, true, ?_⟩
    rintro ⟨e⟩
    have hc := e.hom_inv
    cases hc
  -- (3a) RingCategory additive inverses
  · intro R A
    exact ⟨R.add_neg A⟩
  -- (3b) Positive RingCategory witness (ℤ)
  · refine ⟨zRingCat, (1 : Int), ?_⟩
    rintro ⟨e⟩
    have h10 : (1 : Int) = 0 := e.hom.down
    exact absurd h10 (by decide)
  -- (3c) Negative Rig-vs-Ring separation witness (ℕ)
  · refine ⟨natRigCat, (1 : Nat), ?_, ?_⟩
    · rintro ⟨e⟩
      have h10 : (1 : Nat) = 0 := e.hom.down
      cases h10
    · intro (Y : Nat)
      rintro ⟨e⟩
      have h0 : 1 + Y = 0 := e.hom.down
      rw [Nat.add_comm] at h0
      cases h0
