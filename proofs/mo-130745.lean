import OMAStatements.S_mo_130745

open OMA.S_mo_130745

/-! ### Part 1a: Functoriality and invertibility of zig-zag transport -/

private theorem transport_append {C : SmallCat} {φ : DiscreteFibration C}
    (L : LocalSystemStructure φ) :
    ∀ {a b c} (p : ZigZag C a b) (q : ZigZag C b c) (x : φ.obj c),
      transport L (p.append q) x = transport L p (transport L q x)
  | _, _, _, .nil _, _, _ => rfl
  | _, _, _, .fwd u p, q, x => by
    dsimp only [ZigZag.append, transport]
    rw [transport_append L p q x]
  | _, _, _, .bwd u p, q, x => by
    dsimp only [ZigZag.append, transport]
    rw [transport_append L p q x]

private theorem transport_rev_right {C : SmallCat} {φ : DiscreteFibration C}
    (L : LocalSystemStructure φ) :
    ∀ {a b} (p : ZigZag C a b) (x : φ.obj a),
      transport L p (transport L p.rev x) = x
  | _, _, .nil _, _ => rfl
  | _, _, .fwd u p, x => by
    dsimp only [ZigZag.rev, transport]
    rw [transport_append L p.rev (.bwd u (.nil _)) x]
    dsimp only [transport]
    rw [transport_rev_right L p (L.invMap u x), L.right_inv u x]
  | _, _, .bwd u p, x => by
    dsimp only [ZigZag.rev, transport]
    rw [transport_append L p.rev (.fwd u (.nil _)) x]
    dsimp only [transport]
    rw [transport_rev_right L p (φ.map u x), L.left_inv u x]

private theorem transport_rev_left {C : SmallCat} {φ : DiscreteFibration C}
    (L : LocalSystemStructure φ) :
    ∀ {a b} (p : ZigZag C a b) (y : φ.obj b),
      transport L p.rev (transport L p y) = y
  | _, _, .nil _, _ => rfl
  | _, _, .fwd u p, y => by
    dsimp only [ZigZag.rev, transport]
    rw [transport_append L p.rev (.bwd u (.nil _)) (φ.map u (transport L p y))]
    dsimp only [transport]
    rw [L.left_inv u (transport L p y), transport_rev_left L p y]
  | _, _, .bwd u p, y => by
    dsimp only [ZigZag.rev, transport]
    rw [transport_append L p.rev (.fwd u (.nil _)) (L.invMap u (transport L p y))]
    dsimp only [transport]
    rw [L.right_inv u (transport L p y), transport_rev_left L p y]

/-! ### Part 1b: Converse — factoring through invertible zig-zag action forces bijectivity -/

private theorem zigzag_action_forces_bijective (C : SmallCat) (φ : DiscreteFibration C)
    (act : ∀ {a b}, ZigZag C a b → φ.obj b → φ.obj a)
    (hext : ∀ {a b} (u : C.Hom a b) (x : φ.obj b), act (.fwd u (.nil b)) x = φ.map u x)
    (hright : ∀ {a b} (p : ZigZag C a b) (x : φ.obj a), act p (act p.rev x) = x)
    (hleft : ∀ {a b} (p : ZigZag C a b) (y : φ.obj b), act p.rev (act p y) = y)
    {c c' : C.Obj} (u : C.Hom c c') : IsBijective (φ.map u) := by
  let p : ZigZag C c c' := .fwd u (.nil c')
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have h1 : act p x = act p y := by rw [hext u x, hext u y, hxy]
    have h2 := congrArg (act p.rev) h1
    rw [hleft p x, hleft p y] at h2
    exact h2
  · intro y
    refine ⟨act p.rev y, ?_⟩
    rw [← hext u (act p.rev y), hright p y]

/-! ### Part 2: Exact `π₀(B(∫ φ))` and basepoint monodromy-orbit formula -/

private theorem groth_zigzag_to_base {C : SmallCat} {φ : DiscreteFibration C}
    (L : LocalSystemStructure φ) :
    ∀ {a b : (grothCat φ).Obj}, ZigZag (grothCat φ) a b →
      ∃ p : ZigZag C a.1 b.1, transport L p b.2 = a.2
  | a, _, .nil _ => ⟨.nil a.1, rfl⟩
  | a, b, .fwd u zp => by
    rcases groth_zigzag_to_base L zp with ⟨p, hp⟩
    refine ⟨.fwd u.1 p, ?_⟩
    dsimp only [transport]
    rw [hp, u.2]
  | a, b, .bwd u zp => by
    rcases groth_zigzag_to_base L zp with ⟨p, hp⟩
    refine ⟨.bwd u.1 p, ?_⟩
    dsimp only [transport]
    exact (congrArg (L.invMap u.1) (hp.trans u.2.symm)).trans (L.left_inv u.1 a.2)

private def liftZigZag {C : SmallCat} {φ : DiscreteFibration C}
    (L : LocalSystemStructure φ) :
    ∀ {c₁ c₂ : C.Obj} (p : ZigZag C c₁ c₂) (y : φ.obj c₂),
      ZigZag (grothCat φ) (Sigma.mk c₁ (transport L p y)) (Sigma.mk c₂ y)
  | c, _, .nil _, y => ZigZag.nil (C := grothCat φ) (Sigma.mk c y)
  | _, _, .fwd u p, y =>
      ZigZag.fwd (C := grothCat φ) ⟨u, rfl⟩ (liftZigZag L p y)
  | _, _, .bwd u p, y =>
      ZigZag.bwd (C := grothCat φ) ⟨u, L.right_inv u (transport L p y)⟩ (liftZigZag L p y)

private theorem sameComp_groth_iff (C : SmallCat) (φ : DiscreteFibration C)
    (L : LocalSystemStructure φ) (a b : (grothCat φ).Obj) :
    SameComp (grothCat φ) a b ↔ ∃ p : ZigZag C a.1 b.1, transport L p b.2 = a.2 := by
  constructor
  · rintro ⟨zp⟩
    exact groth_zigzag_to_base L zp
  · rintro ⟨p, hp⟩
    have ha : (Sigma.mk a.1 (transport L p b.2) : (grothCat φ).Obj) = a := by
      rcases a with ⟨c, x⟩
      dsimp only at hp ⊢
      exact congrArg (Sigma.mk c) hp
    exact ha ▸ ⟨liftZigZag L p b.2⟩

private theorem monodromy_orbit_iff (C : SmallCat) (φ : DiscreteFibration C)
    (L : LocalSystemStructure φ)
    (c0 c c' : C.Obj) (p : ZigZag C c0 c) (q : ZigZag C c0 c')
    (x : φ.obj c) (x' : φ.obj c') :
    SameComp (grothCat φ) ⟨c, x⟩ ⟨c', x'⟩ ↔
      ∃ γ : ZigZag C c0 c0, transport L γ (transport L q x') = transport L p x := by
  rw [sameComp_groth_iff C φ L ⟨c, x⟩ ⟨c', x'⟩]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨(p.append r).append q.rev, ?_⟩
    rw [transport_append, transport_append, transport_rev_left, hr]
  · rintro ⟨γ, hγ⟩
    refine ⟨(p.rev.append γ).append q, ?_⟩
    rw [transport_append, transport_append, hγ, transport_rev_left]

/-! ### Part 3a: Negative witness over contractible `Δ¹` (walking arrow) -/

private inductive ArrowHom : Bool → Bool → Type
  | idFalse : ArrowHom false false
  | idTrue : ArrowHom true true
  | arr : ArrowHom false true

private def arrowId : ∀ b : Bool, ArrowHom b b
  | false => .idFalse
  | true => .idTrue

private def arrowComp : ∀ {a b c : Bool}, ArrowHom a b → ArrowHom b c → ArrowHom a c
  | _, _, _, .idFalse, g => g
  | _, _, _, .idTrue, g => g
  | _, _, _, .arr, .idTrue => .arr

private def walkingArrow : SmallCat where
  Obj := Bool
  Hom := ArrowHom
  id := arrowId
  comp := arrowComp
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  comp_assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

private def collapseObj : Bool → Type
  | false => Unit
  | true => Bool

private def collapseMap : ∀ {a b : Bool}, ArrowHom a b → collapseObj b → collapseObj a
  | _, _, .idFalse, u => u
  | _, _, .idTrue, b => b
  | _, _, .arr, _ => ()

private def collapseToPt : DiscreteFibration walkingArrow where
  obj := collapseObj
  map := collapseMap
  map_id {c} x := by cases c <;> rfl
  map_comp u v x := by cases u <;> cases v <;> rfl

/-! ### Parts 3b & 3c: Same base `B(ℤ/2ℤ)` — connected vs disconnected 2-fold cover -/

private def bz2Cat : SmallCat where
  Obj := Unit
  Hom _ _ := Bool
  id _ := false
  comp a b := xor a b
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  comp_assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

private def signFlipFib : DiscreteFibration bz2Cat where
  obj _ := Bool
  map u x := xor u x
  map_id x := by cases x <;> rfl
  map_comp u v x := by cases u <;> cases v <;> cases x <;> rfl

private def signFlipLS : LocalSystemStructure signFlipFib where
  invMap u x := xor u x
  left_inv u x := by cases u <;> cases x <;> rfl
  right_inv u y := by cases u <;> cases y <;> rfl

private def trivTwoFib : DiscreteFibration bz2Cat where
  obj _ := Bool
  map _ x := x
  map_id _ := rfl
  map_comp _ _ _ := rfl

private def trivTwoLS : LocalSystemStructure trivTwoFib where
  invMap _ x := x
  left_inv _ _ := rfl
  right_inv _ _ := rfl

private theorem trivTwo_transport :
    ∀ {a b : bz2Cat.Obj} (p : ZigZag bz2Cat a b) (x : Bool),
      transport trivTwoLS p x = x
  | _, _, .nil _, _ => rfl
  | _, _, .fwd _ p, x => trivTwo_transport p x
  | _, _, .bwd _ p, x => trivTwo_transport p x

/-! ### Main theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_130745.main := by
  refine ⟨?_, zigzag_action_forces_bijective, sameComp_groth_iff, monodromy_orbit_iff, ?_, ?_⟩
  -- (1a)
  · intro C φ L
    exact ⟨transport_append L, transport_rev_right L, transport_rev_left L⟩
  -- (3a) Negative witness over contractible Δ¹
  · refine ⟨walkingArrow, collapseToPt, ?_, ?_, ?_⟩
    · intro a b
      cases a <;> cases b
      · exact ⟨ZigZag.nil (C := walkingArrow) false⟩
      · exact ⟨ZigZag.fwd (C := walkingArrow) ArrowHom.arr (ZigZag.nil (C := walkingArrow) true)⟩
      · exact ⟨ZigZag.bwd (C := walkingArrow) ArrowHom.arr (ZigZag.nil (C := walkingArrow) false)⟩
      · exact ⟨ZigZag.nil (C := walkingArrow) true⟩
    · intro hbij
      have hinj := (hbij ArrowHom.arr).1 false true rfl
      cases hinj
    · refine ⟨true, false, true, ?_, ?_⟩
      · intro h; cases h
      · let x0 : (grothCat collapseToPt).Obj := Sigma.mk false ()
        let xF : (grothCat collapseToPt).Obj := Sigma.mk true false
        let xT : (grothCat collapseToPt).Obj := Sigma.mk true true
        let fF : (grothCat collapseToPt).Hom x0 xF := ⟨ArrowHom.arr, rfl⟩
        let fT : (grothCat collapseToPt).Hom x0 xT := ⟨ArrowHom.arr, rfl⟩
        exact ⟨ZigZag.bwd (C := grothCat collapseToPt) fF
          (ZigZag.fwd (C := grothCat collapseToPt) fT
            (ZigZag.nil (C := grothCat collapseToPt) xT))⟩
  -- (3b) & (3c) Same base B(ℤ/2ℤ): connected vs disconnected 2-fold cover
  · refine ⟨bz2Cat, (), ?_, ?_⟩
    · refine ⟨signFlipFib, signFlipLS, false, true, ?_, ?_⟩
      · intro h; cases h
      · let yF : (grothCat signFlipFib).Obj := Sigma.mk () false
        let yT : (grothCat signFlipFib).Obj := Sigma.mk () true
        let flip : (grothCat signFlipFib).Hom yF yT := ⟨true, rfl⟩
        exact ⟨ZigZag.fwd (C := grothCat signFlipFib) flip
          (ZigZag.nil (C := grothCat signFlipFib) yT)⟩
    · refine ⟨trivTwoFib, trivTwoLS, false, true, ?_, ?_⟩
      · intro h; cases h
      · intro hsc
        rcases (sameComp_groth_iff bz2Cat trivTwoFib trivTwoLS ⟨(), false⟩ ⟨(), true⟩).mp hsc
          with ⟨p, hp⟩
        rw [trivTwo_transport p true] at hp
        cases hp
