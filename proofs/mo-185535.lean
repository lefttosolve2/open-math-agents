import OMAStatements.S_mo_185535

open OMA.S_mo_185535

/-! ### Abelian group helpers -/

private theorem ab_add_zero (G : AbGroup) (x : G.ty) : G.add x G.zero = x :=
  (G.add_comm x G.zero).trans (G.zero_add x)

private theorem ab_add_right_neg (G : AbGroup) (x : G.ty) : G.add x (G.neg x) = G.zero :=
  (G.add_comm x (G.neg x)).trans (G.add_left_neg x)

private theorem ab_sub_eq_zero {G : AbGroup} {x y : G.ty}
    (h : G.add x (G.neg y) = G.zero) : x = y := by
  calc
    x = G.add x G.zero := (ab_add_zero G x).symm
    _ = G.add x (G.add (G.neg y) y) := by rw [G.add_left_neg]
    _ = G.add (G.add x (G.neg y)) y := (G.add_assoc x (G.neg y) y).symm
    _ = G.add G.zero y := by rw [h]
    _ = y := G.zero_add y

private theorem ab_hom_neg {G H : AbGroup} (f : AbHom G H) (x : G.ty) :
    f.val (G.neg x) = H.neg (f.val x) := by
  have h1 : H.add (f.val (G.neg x)) (f.val x) = H.zero := by
    rw [← f.property.2, G.add_left_neg, f.property.1]
  calc
    f.val (G.neg x) = H.add (f.val (G.neg x)) H.zero := (ab_add_zero H _).symm
    _ = H.add (f.val (G.neg x)) (H.add (f.val x) (H.neg (f.val x))) := by
          rw [ab_add_right_neg]
    _ = H.add (H.add (f.val (G.neg x)) (f.val x)) (H.neg (f.val x)) :=
          (H.add_assoc _ _ _).symm
    _ = H.add H.zero (H.neg (f.val x)) := by rw [h1]
    _ = H.neg (f.val x) := H.zero_add _

private theorem ab_inj_of_ker_zero {G H : AbGroup} (f : AbHom G H)
    (hker : ∀ x, f.val x = H.zero → x = G.zero) :
    ∀ x y, f.val x = f.val y → x = y := by
  intro x y hxy
  apply ab_sub_eq_zero
  apply hker
  rw [f.property.2, ab_hom_neg, hxy, ab_add_right_neg]

/-! ### Part 1: Universal exact-couple differential `d^1 ∘ d^1 = 0` -/

private theorem d1_comp_d1 (T : PostnikovTower) (s : Nat) (t : Int)
    (x : (T.E s (t + 1 + 1)).ty) :
    (d1 T (s + 1) t).val ((d1 T s (t + 1)).val x) = (T.E (s + 2) t).zero := by
  cases s with
  | zero =>
    dsimp only [d1]
    have hi : (T.i 0 (t + 1)).val ((T.kInv 0 (t + 1)).val ((T.i0 (t + 1 + 1)).val x)) =
        (T.D 1 (t + 1)).zero := (T.exact_ki 0 (t + 1)).1 _
    rw [hi, (T.kInv 1 t).property.1]
  | succ s' =>
    dsimp only [d1]
    have hi : (T.i (s' + 1) (t + 1)).val
        ((T.kInv (s' + 1) (t + 1)).val ((T.i s' (t + 1 + 1)).val x)) =
        (T.D (s' + 2) (t + 1)).zero := (T.exact_ki (s' + 1) (t + 1)).1 _
    rw [hi, (T.kInv (s' + 2) t).property.1]

/-! ### Part 2: Postnikov tower stabilization -/

private theorem tower_stabilization (T : PostnikovTower) (N : Nat)
    (hzero : ∀ s, N ≤ s → ∀ t, IsZeroAb (T.E (s + 1) t))
    (s : Nat) (hs : N ≤ s) (t : Int) : IsAbIso (T.p s t) := by
  refine ⟨?_, ?_⟩
  · apply ab_inj_of_ker_zero
    intro x hx
    rcases (T.exact_ip s t).2 x hx with ⟨a, ha⟩
    have ha0 : a = (T.E (s + 1) t).zero := hzero s hs t a
    rw [← ha, ha0, (T.i s t).property.1]
  · have hsurj : ∀ t', ∀ y : (T.D s (t' + 1)).ty, ∃ x, (T.p s (t' + 1)).val x = y := by
      intro t' y
      exact (T.exact_pk s t').2 y (hzero s hs t' _)
    have ht : (t - 1) + 1 = t := Int.sub_add_cancel t 1
    exact ht ▸ hsurj (t - 1)

/-! ### Part 3: 2-stage `E^2`-convergence sequence and collapse criterion -/

private def mkPBar (T : PostnikovTower) (t : Int) :
    AbHom (T.D 1 (t + 1)) (KerAb (d1 T 0 t)) :=
  ⟨fun y =>
      ⟨(T.i0Inv (t + 1)).val ((T.p 0 (t + 1)).val y), by
        dsimp only [d1]
        rw [T.i0_right (t + 1)]
        exact (T.exact_pk 0 t).1 y⟩,
   ⟨Subtype.ext (by
      dsimp only [KerAb]
      rw [(T.p 0 (t + 1)).property.1, (T.i0Inv (t + 1)).property.1]),
    fun x y => Subtype.ext (by
      dsimp only [KerAb]
      rw [(T.p 0 (t + 1)).property.2, (T.i0Inv (t + 1)).property.2])⟩⟩

private theorem twoStage_convergence (T : PostnikovTower) (t : Int) :
    ∃ pBar : AbHom (T.D 1 (t + 1)) (KerAb (d1 T 0 t)),
      (∀ y, (T.i0 (t + 1)).val (pBar.val y).val = (T.p 0 (t + 1)).val y) ∧
      ExactAt (d1 T 0 (t + 1)) (T.i 0 (t + 1)) ∧
      ExactAt (T.i 0 (t + 1)) pBar ∧
      (∀ z, ∃ y, pBar.val y = z) := by
  refine ⟨mkPBar T t, ?_, ?_, ?_, ?_⟩
  · intro y
    exact T.i0_right (t + 1) ((T.p 0 (t + 1)).val y)
  · refine ⟨fun a => (T.exact_ki 0 (t + 1)).1 _, ?_⟩
    intro b hb
    rcases (T.exact_ki 0 (t + 1)).2 b hb with ⟨d, hd⟩
    refine ⟨(T.i0Inv (t + 1 + 1)).val d, ?_⟩
    dsimp only [d1]
    rw [T.i0_right (t + 1 + 1), hd]
  · refine ⟨?_, ?_⟩
    · intro a
      apply Subtype.ext
      dsimp only [mkPBar, KerAb]
      rw [(T.exact_ip 0 (t + 1)).1 a, (T.i0Inv (t + 1)).property.1]
    · intro b hb
      have hval : (T.i0Inv (t + 1)).val ((T.p 0 (t + 1)).val b) = (T.E 0 (t + 1)).zero :=
        congrArg Subtype.val hb
      have hpb : (T.p 0 (t + 1)).val b = (T.D 0 (t + 1)).zero := by
        calc
          (T.p 0 (t + 1)).val b
              = (T.i0 (t + 1)).val ((T.i0Inv (t + 1)).val ((T.p 0 (t + 1)).val b)) :=
                (T.i0_right (t + 1) _).symm
          _ = (T.i0 (t + 1)).val (T.E 0 (t + 1)).zero := by rw [hval]
          _ = (T.D 0 (t + 1)).zero := (T.i0 (t + 1)).property.1
      exact (T.exact_ip 0 (t + 1)).2 b hpb
  · intro z
    have hk : (T.kInv 0 t).val ((T.i0 (t + 1)).val z.val) = (T.E 1 t).zero := z.property
    rcases (T.exact_pk 0 t).2 ((T.i0 (t + 1)).val z.val) hk with ⟨y, hy⟩
    refine ⟨y, Subtype.ext ?_⟩
    dsimp only [mkPBar]
    rw [hy, T.i0_left (t + 1)]

private theorem collapse_criterion (T : PostnikovTower) (t : Int)
    (hd0 : ∀ x, (d1 T 0 t).val x = (T.E 1 t).zero)
    (hd1 : ∀ x, (d1 T 0 (t + 1)).val x = (T.E 1 (t + 1)).zero) :
    ShortExact (T.i 0 (t + 1)) (T.p 0 (t + 1)) := by
  refine ⟨?_, T.exact_ip 0 (t + 1), ?_⟩
  · apply ab_inj_of_ker_zero
    intro b hb
    rcases (T.exact_ki 0 (t + 1)).2 b hb with ⟨d, hd⟩
    have h0 : (d1 T 0 (t + 1)).val ((T.i0Inv (t + 1 + 1)).val d) = (T.E 1 (t + 1)).zero :=
      hd1 _
    dsimp only [d1] at h0
    rw [T.i0_right (t + 1 + 1), hd] at h0
    exact h0
  · intro c
    have hk : (T.kInv 0 t).val c = (T.E 1 t).zero := by
      have h0 : (d1 T 0 t).val ((T.i0Inv (t + 1)).val c) = (T.E 1 t).zero := hd0 _
      dsimp only [d1] at h0
      rw [T.i0_right (t + 1)] at h0
      exact h0
    exact (T.exact_pk 0 t).2 c hk

/-! ### Part 4: Concrete 2-stage Postnikov witness (`ℤ --×2--> ℤ --mod2--> ℤ/2ℤ`) -/

private def ZeroAb : AbGroup where
  ty := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  add_left_neg := fun _ => rfl

private def IntAb : AbGroup where
  ty := Int
  zero := 0
  add := fun x y => x + y
  neg := fun x => -x
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg

private def Z2Ab : AbGroup where
  ty := Bool
  zero := false
  add := xor
  neg := fun x => x
  add_assoc := fun x y z => by cases x <;> cases y <;> cases z <;> rfl
  add_comm := fun x y => by cases x <;> cases y <;> rfl
  zero_add := fun x => by cases x <;> rfl
  add_left_neg := fun x => by cases x <;> rfl

private def abId (G : AbGroup) : AbHom G G :=
  ⟨fun x => x, ⟨rfl, fun _ _ => rfl⟩⟩

private def abZero (G H : AbGroup) : AbHom G H :=
  ⟨fun _ => H.zero, ⟨rfl, fun _ _ => (H.zero_add H.zero).symm⟩⟩

private def doubleHom : AbHom IntAb IntAb :=
  ⟨fun (n : Int) => 2 * n,
   ⟨show (2 : Int) * 0 = 0 from rfl,
    fun (x : Int) (y : Int) => Int.mul_add 2 x y⟩⟩

private def isOdd (n : Int) : Bool := decide (n % 2 = 1)

private theorem isOdd_add (a b : Int) : isOdd (a + b) = xor (isOdd a) (isOdd b) := by
  rcases Int.emod_two_eq a with ha | ha <;>
    rcases Int.emod_two_eq b with hb | hb <;>
    simp [isOdd, Int.add_emod, ha, hb]

private def mod2Hom : AbHom IntAb Z2Ab :=
  ⟨isOdd, ⟨rfl, fun x y => isOdd_add x y⟩⟩

private def mod2D (_s : Nat) : Int → AbGroup
  | Int.ofNat 1 => IntAb
  | _ => ZeroAb

private def mod2E : Nat → Int → AbGroup
  | 0, t => mod2D 0 t
  | 1, Int.ofNat 0 => Z2Ab
  | _, _ => ZeroAb

private def mod2P : ∀ (s : Nat) (t : Int), AbHom (mod2D (s + 1) t) (mod2D s t)
  | 0, Int.ofNat 1 => doubleHom
  | 0, Int.ofNat 0 => abId ZeroAb
  | 0, Int.ofNat (_ + 2) => abId ZeroAb
  | 0, Int.negSucc _ => abId ZeroAb
  | _ + 1, t => abId (mod2D 0 t)

private def mod2KInv : ∀ (s : Nat) (t : Int), AbHom (mod2D s (t + 1)) (mod2E (s + 1) t)
  | 0, Int.ofNat 0 => mod2Hom
  | 0, Int.ofNat (_ + 1) => abZero _ ZeroAb
  | 0, Int.negSucc _ => abZero _ ZeroAb
  | _ + 1, _ => abZero _ ZeroAb

private theorem mod2_exact_ip (s : Nat) (t : Int) :
    ExactAt (abZero (mod2E (s + 1) t) (mod2D (s + 1) t)) (mod2P s t) := by
  cases s with
  | zero =>
    cases t with
    | ofNat n =>
      match n with
      | 0 => exact ⟨fun _ => rfl, fun _ _ => ⟨false, rfl⟩⟩
      | 1 =>
        refine ⟨fun _ => by change (2 : Int) * 0 = 0; rfl, ?_⟩
        intro (b : Int) hb
        refine ⟨(), ?_⟩
        change (2 : Int) * b = 0 at hb
        exact (Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0)
          (hb.trans (Int.mul_zero 2).symm)).symm
      | _ + 2 => exact ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩
    | negSucc _ => exact ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩
  | succ _ =>
    exact ⟨fun _ => rfl, fun b hb => ⟨(), hb.symm⟩⟩

private theorem mod2_exact_pk (s : Nat) (t : Int) :
    ExactAt (mod2P s (t + 1)) (mod2KInv s t) := by
  cases s with
  | zero =>
    cases t with
    | ofNat n =>
      match n with
      | 0 =>
        refine ⟨?_, ?_⟩
        · intro (a : Int)
          change isOdd (2 * a) = false
          have h2 : (2 * a) % 2 = 0 := Int.mul_emod_right 2 a
          simp [isOdd, h2]
        · intro (b : Int) hb
          change isOdd b = false at hb
          have hmod : b % 2 = 0 := by
            rcases Int.emod_two_eq b with h0 | h1
            · exact h0
            · exfalso
              simp [isOdd, h1] at hb
          refine ⟨(b / 2 : Int), ?_⟩
          change (2 : Int) * (b / 2) = b
          have hdiv := Int.mul_ediv_add_emod b 2
          rw [hmod, Int.add_zero] at hdiv
          exact hdiv
      | _ + 1 => exact ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩
    | negSucc n =>
      cases n with
      | zero => exact ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩
      | succ _ => exact ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩
  | succ _ =>
    exact ⟨fun _ => rfl, fun b _ => ⟨b, rfl⟩⟩

private theorem mod2_exact_ki (s : Nat) (t : Int) :
    ExactAt (mod2KInv s t) (abZero (mod2E (s + 1) t) (mod2D (s + 1) t)) := by
  cases s with
  | zero =>
    cases t with
    | ofNat n =>
      match n with
      | 0 =>
        refine ⟨fun _ => rfl, ?_⟩
        intro b _
        cases b with
        | false => exact ⟨(0 : Int), rfl⟩
        | true => exact ⟨(1 : Int), rfl⟩
      | _ + 1 => exact ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩
    | negSucc n =>
      cases n with
      | zero => exact ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩
      | succ _ => exact ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩
  | succ _ =>
    exact ⟨fun _ => rfl, fun _ _ => ⟨(mod2D 0 (t + 1)).zero, rfl⟩⟩

private def mod2Tower : PostnikovTower where
  D := mod2D
  E := mod2E
  i0 := fun t => abId (mod2D 0 t)
  i0Inv := fun t => abId (mod2D 0 t)
  i0_left := fun _ _ => rfl
  i0_right := fun _ _ => rfl
  i := fun s t => abZero (mod2E (s + 1) t) (mod2D (s + 1) t)
  p := mod2P
  kInv := mod2KInv
  exact_ip := mod2_exact_ip
  exact_pk := mod2_exact_pk
  exact_ki := mod2_exact_ki

/-! ### Main theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_185535.main := by
  refine ⟨d1_comp_d1, tower_stabilization, twoStage_convergence, collapse_criterion, ?_⟩
  refine ⟨mod2Tower, ?_, ?_, ?_, ?_⟩
  · intro s hs t x
    cases s with
    | zero => cases hs
    | succ _ =>
      change x = ()
      cases x
      rfl
  · refine ⟨show (mod2Tower.E 0 (0 + 1)).ty from (1 : Int), ?_⟩
    intro h
    change (true : Bool) = false at h
    cases h
  · intro h
    rcases h (show (mod2Tower.D 0 1).ty from (1 : Int)) with ⟨(x : Int), hx⟩
    change (2 : Int) * x = 1 at hx
    have h1 : (2 * x) % 2 = 1 % 2 := congrArg (· % 2) hx
    rw [Int.mul_emod_right] at h1
    exact absurd h1 (by decide)
  · refine ⟨mkPBar mod2Tower 0, fun _ => rfl, ?_, ?_⟩
    · intro (x : Int) (y : Int) hxy
      have hval : (2 : Int) * x = 2 * y := congrArg Subtype.val hxy
      exact Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0) hval
    · intro z
      rcases (mod2Tower.exact_pk 0 0).2 z.val z.property with ⟨y, hy⟩
      exact ⟨y, Subtype.ext hy⟩
