import OMAStatements.S_mo_245448

open OMA.S_mo_245448

/-! ### Abelian group helpers -/

private theorem ab_add_zero (G : AbGroup) (x : G.ty) : G.add x G.zero = x :=
  (G.add_comm x G.zero).trans (G.zero_add x)

private theorem ab_add_right_neg (G : AbGroup) (x : G.ty) : G.add x (G.neg x) = G.zero :=
  (G.add_comm x (G.neg x)).trans (G.add_left_neg x)

private theorem ab_neg_zero (G : AbGroup) : G.neg G.zero = G.zero :=
  (ab_add_zero G (G.neg G.zero)).symm.trans (G.add_left_neg G.zero)

private theorem ab_sub_eq_zero {G : AbGroup} {x y : G.ty}
    (h : G.add x (G.neg y) = G.zero) : x = y := by
  calc
    x = G.add x G.zero := (ab_add_zero G x).symm
    _ = G.add x (G.add (G.neg y) y) := by rw [G.add_left_neg]
    _ = G.add (G.add x (G.neg y)) y := (G.add_assoc x (G.neg y) y).symm
    _ = G.add G.zero y := by rw [h]
    _ = y := G.zero_add y

/-! ### Part 1: Universal Stasheff `A_∞`-obstruction invariance -/

private theorem stasheff_obstruction (A B : GradedMinimalAInf) (φ : GradedAInfIso A B)
    (x y z : A.G.ty)
    (hm1 : A.m2 x y = A.G.zero) (hm2 : A.m2 y z = A.G.zero)
    (hb1 : B.m2 (φ.f1.val x) (φ.f2 y z) = B.G.zero)
    (hb2 : B.m2 (φ.f2 x y) (φ.f1.val z) = B.G.zero) :
    φ.f1.val (A.m3 x y z) = B.m3 (φ.f1.val x) (φ.f1.val y) (φ.f1.val z) := by
  have h := φ.stasheff x y z
  rw [hm1, hm2, hb1, hb2, φ.f2_zero_left, φ.f2_zero_right, ab_neg_zero,
      B.G.zero_add, B.G.zero_add] at h
  exact ab_sub_eq_zero h

/-! ### Part 2: Reflexivity of `GradedAInfIso` -/

private theorem ainf_refl (A : GradedMinimalAInf) : Nonempty (GradedAInfIso A A) :=
  ⟨{ f1 := ⟨fun x => x, ⟨rfl, fun _ _ => rfl⟩⟩
     f1_iso := ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
     f1_deg := fun _ _ hx => hx
     f1_one := rfl
     f1_m2 := fun _ _ => rfl
     f2 := fun _ _ => A.G.zero
     f2_zero_left := fun _ => rfl
     f2_zero_right := fun _ => rfl
     f2_deg := fun i j _ _ _ _ => A.zero_deg (i + j - 1)
     stasheff := fun x y z => by
       dsimp only
       rw [ab_add_right_neg, A.m2_zero_left, A.m2_zero_right, ab_neg_zero,
           A.G.zero_add, A.G.zero_add] }⟩

/-! ### Part 3: Non-trivial positive Keller compact-generator witness -/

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

private def kellerH : Int → AbGroup
  | Int.ofNat 0 => IntAb
  | _ => ZeroAb

private def kellerDerived : DerivedModel where
  Obj := Bool
  zeroObj := false
  hom X Y i :=
    match X, Y with
    | true, true => kellerH i
    | _, _ => ZeroAb
  isCompact _ := True

/-! ### Part 4: Characteristic-0 separation witness (`A_formal` vs `A_nonformal`) -/

private abbrev TriInt : Type := Int × Int × Int

private def TriAb : AbGroup where
  ty := TriInt
  zero := (0, 0, 0)
  add a b := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
  neg a := (-a.1, -a.2.1, -a.2.2)
  add_assoc a b c := by
    refine Prod.ext (Int.add_assoc a.1 b.1 c.1)
      (Prod.ext (Int.add_assoc a.2.1 b.2.1 c.2.1) (Int.add_assoc a.2.2 b.2.2 c.2.2))
  add_comm a b := by
    refine Prod.ext (Int.add_comm a.1 b.1)
      (Prod.ext (Int.add_comm a.2.1 b.2.1) (Int.add_comm a.2.2 b.2.2))
  zero_add a := by
    refine Prod.ext (Int.zero_add a.1)
      (Prod.ext (Int.zero_add a.2.1) (Int.zero_add a.2.2))
  add_left_neg a := by
    refine Prod.ext (Int.add_left_neg a.1)
      (Prod.ext (Int.add_left_neg a.2.1) (Int.add_left_neg a.2.2))

private def triDeg : Nat → TriInt → Prop
  | 0, a => a.2.1 = 0 ∧ a.2.2 = 0
  | 1, a => a.1 = 0 ∧ a.2.2 = 0
  | 2, a => a.1 = 0 ∧ a.2.1 = 0
  | _ + 3, a => a.1 = 0 ∧ a.2.1 = 0 ∧ a.2.2 = 0

private theorem triDeg_zero (n : Nat) : triDeg n (0, 0, 0) := by
  match n with
  | 0 => exact ⟨rfl, rfl⟩
  | 1 => exact ⟨rfl, rfl⟩
  | 2 => exact ⟨rfl, rfl⟩
  | _ + 3 => exact ⟨rfl, rfl, rfl⟩

private def triM2 (a b : TriInt) : TriInt :=
  (a.1 * b.1, a.1 * b.2.1 + a.2.1 * b.1, a.1 * b.2.2 + a.2.2 * b.1)

private theorem triM2_zero_left (b : TriInt) : triM2 (0, 0, 0) b = (0, 0, 0) := by
  simp only [triM2, Int.zero_mul, Int.add_zero]

private theorem triM2_zero_right (a : TriInt) : triM2 a (0, 0, 0) = (0, 0, 0) := by
  simp only [triM2, Int.mul_zero, Int.add_zero]

private theorem triM2_one_left (a : TriInt) : triM2 (1, 0, 0) a = a := by
  rcases a with ⟨a0, a1, a2⟩
  simp only [triM2, Int.one_mul, Int.zero_mul, Int.add_zero]

private theorem triM2_one_right (a : TriInt) : triM2 a (1, 0, 0) = a := by
  rcases a with ⟨a0, a1, a2⟩
  simp only [triM2, Int.mul_one, Int.mul_zero, Int.zero_add]

private theorem triM2_assoc_coord (a0 a1 b0 b1 c0 c1 : Int) :
    (a0 * b0) * c1 + (a0 * b1 + a1 * b0) * c0 =
    a0 * (b0 * c1 + b1 * c0) + a1 * (b0 * c0) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.add_assoc]

private theorem triM2_assoc (a b c : TriInt) :
    triM2 (triM2 a b) c = triM2 a (triM2 b c) := by
  dsimp only [triM2]
  exact Prod.ext (Int.mul_assoc a.1 b.1 c.1)
    (Prod.ext (triM2_assoc_coord a.1 a.2.1 b.1 b.2.1 c.1 c.2.1)
              (triM2_assoc_coord a.1 a.2.2 b.1 b.2.2 c.1 c.2.2))

private theorem triM2_deg (i j : Nat) (a b : TriInt)
    (ha : triDeg i a) (hb : triDeg j b) : triDeg (i + j) (triM2 a b) := by
  rcases a with ⟨a0, a1, a2⟩
  rcases b with ⟨b0, b1, b2⟩
  match i, j with
  | 0, 0 => rcases ha with ⟨rfl, rfl⟩; rcases hb with ⟨rfl, rfl⟩; simp [triDeg, triM2]
  | 0, 1 => rcases ha with ⟨rfl, rfl⟩; rcases hb with ⟨rfl, rfl⟩; simp [triDeg, triM2]
  | 1, 0 => rcases ha with ⟨rfl, rfl⟩; rcases hb with ⟨rfl, rfl⟩; simp [triDeg, triM2]
  | 0, 2 => rcases ha with ⟨rfl, rfl⟩; rcases hb with ⟨rfl, rfl⟩; simp [triDeg, triM2]
  | 2, 0 => rcases ha with ⟨rfl, rfl⟩; rcases hb with ⟨rfl, rfl⟩; simp [triDeg, triM2]
  | 1, 1 => rcases ha with ⟨rfl, rfl⟩; rcases hb with ⟨rfl, rfl⟩; simp [triDeg, triM2]
  | 1, 2 => rcases ha with ⟨rfl, rfl⟩; rcases hb with ⟨rfl, rfl⟩; simp [triDeg, triM2]
  | 2, 1 => rcases ha with ⟨rfl, rfl⟩; rcases hb with ⟨rfl, rfl⟩; simp [triDeg, triM2]
  | 2, 2 => rcases ha with ⟨rfl, rfl⟩; rcases hb with ⟨rfl, rfl⟩; simp [triDeg, triM2]
  | _ + 3, _ =>
    rcases ha with ⟨rfl, rfl, rfl⟩
    rw [triM2_zero_left]
    exact triDeg_zero _
  | _, _ + 3 =>
    rcases hb with ⟨rfl, rfl, rfl⟩
    rw [triM2_zero_right]
    exact triDeg_zero _

private def triM3NonFormal (a b c : TriInt) : TriInt :=
  (0, 0, a.2.1 * b.2.1 * c.2.1)

private theorem triM3NonFormal_deg (i j k : Nat) (a b c : TriInt)
    (ha : triDeg i a) (hb : triDeg j b) (hc : triDeg k c) :
    triDeg (i + j + k - 1) (triM3NonFormal a b c) := by
  match i, j, k with
  | 1, 1, 1 => exact ⟨rfl, rfl⟩
  | 0, _, _ =>
    have h0 : a.2.1 = 0 := ha.1
    dsimp only [triM3NonFormal]
    rw [h0, Int.zero_mul, Int.zero_mul]
    exact triDeg_zero _
  | 2, _, _ =>
    have h0 : a.2.1 = 0 := ha.2
    dsimp only [triM3NonFormal]
    rw [h0, Int.zero_mul, Int.zero_mul]
    exact triDeg_zero _
  | _ + 3, _, _ =>
    have h0 : a.2.1 = 0 := ha.2.1
    dsimp only [triM3NonFormal]
    rw [h0, Int.zero_mul, Int.zero_mul]
    exact triDeg_zero _
  | 1, 0, _ =>
    have h0 : b.2.1 = 0 := hb.1
    dsimp only [triM3NonFormal]
    rw [h0, Int.mul_zero, Int.zero_mul]
    exact triDeg_zero _
  | 1, 2, _ =>
    have h0 : b.2.1 = 0 := hb.2
    dsimp only [triM3NonFormal]
    rw [h0, Int.mul_zero, Int.zero_mul]
    exact triDeg_zero _
  | 1, _ + 3, _ =>
    have h0 : b.2.1 = 0 := hb.2.1
    dsimp only [triM3NonFormal]
    rw [h0, Int.mul_zero, Int.zero_mul]
    exact triDeg_zero _
  | 1, 1, 0 =>
    have h0 : c.2.1 = 0 := hc.1
    dsimp only [triM3NonFormal]
    rw [h0, Int.mul_zero]
    exact triDeg_zero _
  | 1, 1, 2 =>
    have h0 : c.2.1 = 0 := hc.2
    dsimp only [triM3NonFormal]
    rw [h0, Int.mul_zero]
    exact triDeg_zero _
  | 1, 1, _ + 3 =>
    have h0 : c.2.1 = 0 := hc.2.1
    dsimp only [triM3NonFormal]
    rw [h0, Int.mul_zero]
    exact triDeg_zero _

private def formalAInf : GradedMinimalAInf where
  G := TriAb
  isDeg := triDeg
  zero_deg := triDeg_zero
  one := (1, 0, 0)
  one_deg := ⟨rfl, rfl⟩
  m2 := triM2
  m2_zero_left := triM2_zero_left
  m2_zero_right := triM2_zero_right
  m2_one_left := triM2_one_left
  m2_one_right := triM2_one_right
  m2_assoc := triM2_assoc
  m2_deg := triM2_deg
  m3 := fun _ _ _ => (0, 0, 0)
  m3_deg := fun i j k _ _ _ _ _ _ => triDeg_zero (i + j + k - 1)

private def nonFormalAInf : GradedMinimalAInf where
  G := TriAb
  isDeg := triDeg
  zero_deg := triDeg_zero
  one := (1, 0, 0)
  one_deg := ⟨rfl, rfl⟩
  m2 := triM2
  m2_zero_left := triM2_zero_left
  m2_zero_right := triM2_zero_right
  m2_one_left := triM2_one_left
  m2_one_right := triM2_one_right
  m2_assoc := triM2_assoc
  m2_deg := triM2_deg
  m3 := triM3NonFormal
  m3_deg := triM3NonFormal_deg

private theorem nsmul_triOne : ∀ n : Nat, nsmulAb TriAb n (1, 0, 0) = (Int.ofNat n, 0, 0)
  | 0 => rfl
  | n + 1 => by
    dsimp only [nsmulAb]
    rw [nsmul_triOne n]
    dsimp only [TriAb]
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    exact Int.add_comm 1 (Int.ofNat n)

private theorem tri_hasCharZero : ∀ n : Nat, n ≠ 0 → nsmulAb TriAb n (1, 0, 0) ≠ (0, 0, 0) := by
  intro n hn hEq
  rw [nsmul_triOne n] at hEq
  have h0 : Int.ofNat n = Int.ofNat 0 := congrArg Prod.fst hEq
  cases n with
  | zero => exact hn rfl
  | succ m =>
    have hnat : m + 1 = 0 := Int.ofNat.inj h0
    cases hnat

private theorem int_cube_eq_zero {c : Int} (h : c * c * c = 0) : c = 0 := by
  rcases Int.mul_eq_zero.mp h with h2 | h1
  · rcases Int.mul_eq_zero.mp h2 with h0 | h0 <;> exact h0
  · exact h1

/-! ### Main theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_245448.main := by
  refine ⟨stasheff_obstruction, ainf_refl, ?_, ?_⟩
  -- (3) Positive Keller dg-Morita compact-generator witness
  · refine ⟨kellerDerived, kellerH, true, ?_, ?_, trivial, ?_⟩
    · intro h; cases h
    · intro i
      exact ⟨⟨fun x => x, ⟨rfl, fun _ _ => rfl⟩⟩, ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩⟩
    · intro N hN
      cases N with
      | false => rfl
      | true =>
        have h10 : (1 : Int) = 0 := hN (Int.ofNat 0) (1 : Int)
        exact absurd h10 (by decide)
  -- (4) Concrete characteristic-0 separation witness
  · refine ⟨formalAInf, nonFormalAInf, tri_hasCharZero, tri_hasCharZero, ?_, ?_, ?_⟩
    · exact ⟨{ f1 := ⟨fun x => x, ⟨rfl, fun _ _ => rfl⟩⟩
               f1_iso := ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
               f1_deg := fun _ _ hx => hx
               f1_one := rfl
               f1_m2 := fun _ _ => rfl }⟩
    · refine ⟨(0, 1, 0), (0, 1, 0), (0, 1, 0), ?_⟩
      intro h
      have h10 : (1 : Int) = 0 := congrArg (fun p : TriInt => p.2.2) h
      exact absurd h10 (by decide)
    · intro φ
      let e : TriInt := (0, 1, 0)
      have he : formalAInf.isDeg 1 e := ⟨rfl, rfl⟩
      have hf1e : nonFormalAInf.isDeg 1 (φ.f1.val e) := φ.f1_deg 1 e he
      have hf2ee : nonFormalAInf.isDeg 1 (φ.f2 e e) := φ.f2_deg 1 1 e e he he
      have hb1 : nonFormalAInf.m2 (φ.f1.val e) (φ.f2 e e) = nonFormalAInf.G.zero := by
        simp only [nonFormalAInf, TriAb, triM2, hf1e.1, hf1e.2, hf2ee.1, hf2ee.2,
                   Int.zero_mul, Int.mul_zero, Int.add_zero]
      have hb2 : nonFormalAInf.m2 (φ.f2 e e) (φ.f1.val e) = nonFormalAInf.G.zero := by
        simp only [nonFormalAInf, TriAb, triM2, hf1e.1, hf1e.2, hf2ee.1, hf2ee.2,
                   Int.zero_mul, Int.mul_zero, Int.add_zero]
      have hm2e : formalAInf.m2 e e = formalAInf.G.zero := rfl
      have hobs := stasheff_obstruction formalAInf nonFormalAInf φ e e e hm2e hm2e hb1 hb2
      have hlhs : φ.f1.val (formalAInf.m3 e e e) = nonFormalAInf.G.zero := φ.f1.property.1
      rw [hlhs] at hobs
      have hcube : (φ.f1.val e).2.1 * (φ.f1.val e).2.1 * (φ.f1.val e).2.1 = 0 :=
        (congrArg (fun p : TriInt => p.2.2) hobs).symm
      have hc0 : (φ.f1.val e).2.1 = 0 := int_cube_eq_zero hcube
      have hf1_eq_zero : φ.f1.val e = φ.f1.val formalAInf.G.zero := by
        rw [φ.f1.property.1]
        exact Prod.ext hf1e.1 (Prod.ext hc0 hf1e.2)
      have he_eq_zero : e = formalAInf.G.zero := φ.f1_iso.1 e formalAInf.G.zero hf1_eq_zero
      have h10 : (1 : Int) = 0 := congrArg (fun p : TriInt => p.2.1) he_eq_zero
      exact absurd h10 (by decide)
