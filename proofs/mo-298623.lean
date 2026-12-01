import OMAStatements.S_mo_298623

namespace SuzukiCounterexample

open scoped IsMulCommutative

-- Coefficients in the polynomial basis of F₂[X]/(X^6 + X + 1).
abbrev E := BitVec 6
abbrev F₂ := BitVec 1

def select {n : Nat} (b : Bool) (x : BitVec n) : BitVec n :=
  if b then x else 0

theorem select_add {n : Nat} (b : Bool) (x y : BitVec n) :
    select b (x ^^^ y) = select b x ^^^ select b y := by
  cases b <;> simp [select]

theorem select_bit {n : Nat} (b c : Bool) (x : BitVec n) :
    select (b ^^ c) x = select b x ^^^ select c x := by
  cases b <;> cases c <;> simp [select]

def shift (a : E) : E := (a <<< 1) ^^^ select (a.getLsbD 5) 3

theorem shift_add (a b : E) : shift (a ^^^ b) = shift a ^^^ shift b := by
  simp only [shift, BitVec.shiftLeft_xor_distrib, BitVec.getLsbD_xor, select_bit]
  ac_rfl

def mul (a b : E) : E :=
  select (b.getLsbD 0) a ^^^
  select (b.getLsbD 1) (shift a) ^^^
  select (b.getLsbD 2) (shift (shift a)) ^^^
  select (b.getLsbD 3) (shift (shift (shift a))) ^^^
  select (b.getLsbD 4) (shift (shift (shift (shift a)))) ^^^
  select (b.getLsbD 5) (shift (shift (shift (shift (shift a)))))

theorem mul_add_left (a b c : E) : mul (a ^^^ b) c = mul a c ^^^ mul b c := by
  simp only [mul, shift_add, select_add]
  ac_rfl

theorem mul_add_right (a b c : E) : mul a (b ^^^ c) = mul a b ^^^ mul a c := by
  simp only [mul, BitVec.getLsbD_xor, select_bit]
  ac_rfl

theorem mul_zero (a : E) : mul a 0#6 = 0#6 := by simp [mul, select]
theorem zero_mul (a : E) : mul 0#6 a = 0#6 := by
  have h := mul_add_left 0 0 a
  simpa using h

-- The fourth-power map, written as a linear map on the polynomial basis.
def fourth (a : E) : E :=
  select (a.getLsbD 0) 1 ^^^ select (a.getLsbD 1) 16 ^^^ select (a.getLsbD 2) 12 ^^^
  select (a.getLsbD 3) 5 ^^^ select (a.getLsbD 4) 19 ^^^ select (a.getLsbD 5) 60

def sixteenth (a : E) : E := fourth (fourth a)
def twist (a b : E) : E := mul a (fourth b)
def fifth (a : E) : E := twist a a

theorem fourth_add (a b : E) : fourth (a ^^^ b) = fourth a ^^^ fourth b := by
  simp only [fourth, BitVec.getLsbD_xor, select_bit]
  ac_rfl

theorem sixteenth_add (a b : E) : sixteenth (a ^^^ b) = sixteenth a ^^^ sixteenth b := by
  simp only [sixteenth, fourth_add]

theorem twist_add_left (a b c : E) : twist (a ^^^ b) c = twist a c ^^^ twist b c :=
  mul_add_left a b (fourth c)
theorem twist_add_right (a b c : E) : twist a (b ^^^ c) = twist a b ^^^ twist a c := by
  simp only [twist, fourth_add, mul_add_right]
theorem zero_twist (a : E) : twist 0#6 a = 0#6 := zero_mul _
theorem twist_zero (a : E) : twist a 0#6 = 0#6 := mul_zero _

-- Bilinearity reduces the Frobenius compatibility and the scaling identity
-- to calculations on pairs of polynomial basis vectors.
def basis : Fin 6 → E := fun i => (1 : E) <<< i.val

theorem basis_expand (a : E) :
    a = select (a.getLsbD 0) (basis 0) ^^^ select (a.getLsbD 1) (basis 1) ^^^
    select (a.getLsbD 2) (basis 2) ^^^ select (a.getLsbD 3) (basis 3) ^^^
    select (a.getLsbD 4) (basis 4) ^^^ select (a.getLsbD 5) (basis 5) := by
  have h : ∀ a : E,
    a = select (a.getLsbD 0) (basis 0) ^^^ select (a.getLsbD 1) (basis 1) ^^^
    select (a.getLsbD 2) (basis 2) ^^^ select (a.getLsbD 3) (basis 3) ^^^
    select (a.getLsbD 4) (basis 4) ^^^ select (a.getLsbD 5) (basis 5) := by decide +kernel
  exact h a

theorem linear_ext {f g : E → E} (f0 : f 0#6 = 0#6) (g0 : g 0#6 = 0#6)
    (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y) (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y)
    (h : ∀ i, f (basis i) = g (basis i)) (a : E) : f a = g a := by
  have hs (b : Bool) (i : Fin 6) : f (select b (basis i)) = g (select b (basis i)) := by
    cases b <;> simp [select, f0, g0, h]
  conv_lhs => arg 1; rw [basis_expand a]
  conv_rhs => arg 1; rw [basis_expand a]
  simp only [hf, hg, hs]

theorem bilinear_ext {f g : E → E → E}
    (fl : ∀ x y z, f (x ^^^ y) z = f x z ^^^ f y z)
    (fr : ∀ x y z, f x (y ^^^ z) = f x y ^^^ f x z)
    (gl : ∀ x y z, g (x ^^^ y) z = g x z ^^^ g y z)
    (gr : ∀ x y z, g x (y ^^^ z) = g x y ^^^ g x z)
    (h : ∀ i j, f (basis i) (basis j) = g (basis i) (basis j))
    (a b : E) : f a b = g a b := by
  have zero_of_add (F : E → E) (hh : ∀ x y, F (x ^^^ y) = F x ^^^ F y) : F 0#6 = 0#6 := by
    simpa using hh 0 0
  exact linear_ext (f := fun x => f x b) (g := fun x => g x b) (zero_of_add (fun x => f x b) (fun x y => fl x y b))
    (zero_of_add (fun x => g x b) (fun x y => gl x y b))
    (fun x y => fl x y b) (fun x y => gl x y b)
    (fun i => linear_ext (zero_of_add (f (basis i)) (fr (basis i)))
      (zero_of_add (g (basis i)) (gr (basis i))) (fr (basis i)) (gr (basis i)) (h i) b) a

theorem field_mul_assoc (a b c : E) : mul (mul a b) c = mul a (mul b c) := by
  have hb : ∀ i j k : Fin 6, mul (mul (basis i) (basis j)) (basis k) =
      mul (basis i) (mul (basis j) (basis k)) := by decide +kernel
  have h (i : Fin 6) (y z : E) :
      mul (mul (basis i) y) z = mul (basis i) (mul y z) := by
    refine bilinear_ext (f := fun x y => mul (mul (basis i) x) y)
      (g := fun x y => mul (basis i) (mul x y)) ?_ ?_ ?_ ?_ (hb i) y z
    · simp only [mul_add_left, mul_add_right, implies_true]
    · simp only [mul_add_right, implies_true]
    · simp only [mul_add_left, mul_add_right, implies_true]
    · simp only [mul_add_right, implies_true]
  refine linear_ext (f := fun x => mul (mul x b) c) (g := fun x => mul x (mul b c))
    ?_ ?_ ?_ ?_ (fun i => h i b c) a
  · simp only [zero_mul]
  · simp only [zero_mul]
  · simp only [mul_add_left, implies_true]
  · simp only [mul_add_left, implies_true]

theorem fourth_twist (a b : E) :
    fourth (twist a b) = mul (fourth a) (sixteenth b) := by
  refine bilinear_ext (f := fun x y => fourth (twist x y))
    (g := fun x y => mul (fourth x) (sixteenth y)) ?_ ?_ ?_ ?_ ?_ a b
  · simp only [twist_add_left, fourth_add, implies_true]
  · simp only [twist_add_right, fourth_add, implies_true]
  · simp only [fourth_add, mul_add_left, implies_true]
  · simp only [sixteenth_add, mul_add_right, implies_true]
  · decide +kernel

theorem scale_twist (a b : E) :
    twist (mul 2 a) (mul 2 b) = mul 32 (twist a b) := by
  refine bilinear_ext (f := fun x y => twist (mul 2 x) (mul 2 y))
    (g := fun x y => mul 32 (twist x y)) ?_ ?_ ?_ ?_ ?_ a b
  · simp only [mul_add_right, twist_add_left, implies_true]
  · simp only [mul_add_right, twist_add_right, implies_true]
  · simp only [twist_add_left, mul_add_right, implies_true]
  · simp only [twist_add_right, mul_add_right, implies_true]
  · decide +kernel

structure G where
  z : E
  a : E

def gmul (x y : G) : G := ⟨x.z ^^^ y.z ^^^ twist x.a y.a, x.a ^^^ y.a⟩
def ginv (x : G) : G := ⟨x.z ^^^ fifth x.a, x.a⟩

instance : Mul G := ⟨gmul⟩
instance : One G := ⟨⟨0, 0⟩⟩
instance : Inv G := ⟨ginv⟩

theorem g_assoc (x y w : G) : (x * y) * w = x * (y * w) := by
  change G.mk ((x.z ^^^ y.z ^^^ twist x.a y.a) ^^^ w.z ^^^ twist (x.a ^^^ y.a) w.a)
    ((x.a ^^^ y.a) ^^^ w.a) =
    G.mk (x.z ^^^ (y.z ^^^ w.z ^^^ twist y.a w.a) ^^^ twist x.a (y.a ^^^ w.a))
      (x.a ^^^ (y.a ^^^ w.a))
  rw [twist_add_left, twist_add_right, BitVec.xor_assoc x.a y.a w.a]
  congr 1
  ac_rfl

instance : Group G := Group.ofLeftAxioms g_assoc
  (fun x => by
    change G.mk (0 ^^^ x.z ^^^ twist 0 x.a) (0 ^^^ x.a) = x
    cases x
    simp [zero_twist])
  (fun x => by
    change G.mk ((x.z ^^^ fifth x.a) ^^^ x.z ^^^ fifth x.a) (x.a ^^^ x.a) = G.mk 0 0
    rw [show (x.z ^^^ fifth x.a) ^^^ x.z ^^^ fifth x.a =
      (x.z ^^^ x.z) ^^^ (fifth x.a ^^^ fifth x.a) by ac_rfl]
    simp)

def tr (c x : E) : F₂ := (mul c x).extractLsb' 5 1
theorem tr_add (c x y : E) : tr c (x ^^^ y) = tr c x ^^^ tr c y := by
  simp only [tr, mul_add_right, BitVec.extractLsb'_xor]

theorem tr_zero (c : E) : tr c 0#6 = 0#1 := by rw [tr, mul_zero]; rfl

def cocycle (c : E) (x y : G) : F₂ :=
  tr c (mul x.z (sixteenth y.a) ^^^ mul x.a (fourth y.z))

theorem cocycle_assoc (c : E) (x y w : G) :
    cocycle c x y ^^^ cocycle c (x * y) w =
      cocycle c y w ^^^ cocycle c x (y * w) := by
  simp only [cocycle, show (x * y).z = x.z ^^^ y.z ^^^ twist x.a y.a from rfl,
    show (x * y).a = x.a ^^^ y.a from rfl,
    show (y * w).z = y.z ^^^ w.z ^^^ twist y.a w.a from rfl,
    show (y * w).a = y.a ^^^ w.a from rfl, mul_add_left, mul_add_right,
    fourth_add, sixteenth_add, tr_add]
  rw [fourth_twist]
  simp only [twist, field_mul_assoc]

  ac_rfl

theorem cocycle_one (c : E) (x : G) : cocycle c 1 x = 0#1 := by
  change tr c (mul 0#6 (sixteenth x.a) ^^^ mul 0#6 (fourth x.z)) = 0#1
  simp [zero_mul, tr_zero]

structure P (c : E) where
  t : F₂
  g : G

def pmul {c : E} (x y : P c) : P c := ⟨x.t ^^^ y.t ^^^ cocycle c x.g y.g, x.g * y.g⟩
def pinv {c : E} (x : P c) : P c := ⟨x.t ^^^ cocycle c x.g⁻¹ x.g, x.g⁻¹⟩

instance {c : E} : Mul (P c) := ⟨pmul⟩
instance {c : E} : One (P c) := ⟨⟨0, 1⟩⟩
instance {c : E} : Inv (P c) := ⟨pinv⟩

instance {c : E} : Group (P c) := Group.ofLeftAxioms
  (fun x y w => by
    change P.mk ((x.t ^^^ y.t ^^^ cocycle c x.g y.g) ^^^ w.t ^^^ cocycle c (x.g * y.g) w.g)
      ((x.g * y.g) * w.g) =
      P.mk (x.t ^^^ (y.t ^^^ w.t ^^^ cocycle c y.g w.g) ^^^ cocycle c x.g (y.g * w.g))
        (x.g * (y.g * w.g))
    rw [mul_assoc x.g y.g w.g]
    congr 1
    calc
      _ = (x.t ^^^ y.t ^^^ w.t) ^^^
          (cocycle c x.g y.g ^^^ cocycle c (x.g * y.g) w.g) := by ac_rfl
      _ = _ := by rw [cocycle_assoc]; ac_rfl)
  (fun x => by
    change P.mk (0 ^^^ x.t ^^^ cocycle c 1 x.g) (1 * x.g) = x
    cases x
    simp [cocycle_one])
  (fun x => by
    change P.mk ((x.t ^^^ cocycle c x.g⁻¹ x.g) ^^^ x.t ^^^ cocycle c x.g⁻¹ x.g)
      (x.g⁻¹ * x.g) = P.mk 0 1
    rw [show (x.t ^^^ cocycle c x.g⁻¹ x.g) ^^^ x.t ^^^ cocycle c x.g⁻¹ x.g =
      (x.t ^^^ x.t) ^^^ (cocycle c x.g⁻¹ x.g ^^^ cocycle c x.g⁻¹ x.g) by ac_rfl]
    simp)

def proj (c : E) : P c →* G :=
  { toFun := P.g, map_one' := rfl, map_mul' := fun _ _ => rfl }

theorem proj_surj (c : E) : Function.Surjective (proj c) := fun x => ⟨⟨0,x⟩, rfl⟩

def same (a b : E) : Prop := twist a b = twist b a
instance (a b : E) : Decidable (same a b) := inferInstanceAs (Decidable (twist a b = twist b a))

theorem xor_cancel {n : Nat} {x y z : BitVec n} : (x ^^^ y = x ^^^ z) ↔ y = z := by
  constructor
  · intro h
    simpa only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
      using congrArg (fun w => x ^^^ w) h
  · rintro rfl
    rfl

theorem g_comm (x y : G) : x * y = y * x ↔ same x.a y.a := by
  cases x with
  | mk z a =>
    cases y with
    | mk w b =>
      change G.mk (z ^^^ w ^^^ twist a b) (a ^^^ b) =
        G.mk (w ^^^ z ^^^ twist b a) (b ^^^ a) ↔ _
      simp only [G.mk.injEq, BitVec.xor_comm w z, BitVec.xor_comm b a, xor_cancel, and_true, same]

theorem g_center (x : G) : x ∈ Subgroup.center G ↔ x.a = 0 := by
  have h : ∀ a : E, a ≠ 0 → ¬ same 1 a ∨ ¬ same 2 a := by decide +kernel
  rw [Subgroup.mem_center_iff]
  simp only [g_comm]
  refine ⟨fun hx => ?_, fun hx y => ?_⟩
  · by_contra hn
    exact (h x.a hn).elim (fun h1 => h1 (hx ⟨0, 1⟩)) (fun h2 => h2 (hx ⟨0, 2⟩))
  · change x.a = 0#6 at hx
    simp [same, hx, twist_zero, zero_twist]

theorem g_square (x : G) : x * x = ⟨fifth x.a, 0⟩ := by
  change G.mk (x.z ^^^ x.z ^^^ fifth x.a) (x.a ^^^ x.a) = _
  simp

theorem involution (x : G) : orderOf x = 2 ↔ x.a = 0 ∧ x.z ≠ 0 := by
  have nz : ∀ a : E, fifth a = 0 ↔ a = 0 := by decide +kernel
  have hpow : x ^ 2 = 1 ↔ x.a = 0 := by
    rw [pow_two, g_square]
    change G.mk (fifth x.a) 0 = G.mk 0 0 ↔ _
    simpa only [G.mk.injEq, and_true] using nz x.a
  have hone : x = 1 ↔ x.z = 0 ∧ x.a = 0 := by
    cases x
    change G.mk _ _ = G.mk 0 0 ↔ _
    rw [G.mk.injEq]
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨fun h => ?_, fun h => orderOf_eq_prime (hpow.mpr h.1) (fun e => h.2 (hone.mp e).1)⟩
  refine ⟨hpow.mp ?_, fun hz => ?_⟩
  · rw [← h, pow_orderOf_eq_one]
  · have hx : x.a = 0 := hpow.mp (h ▸ pow_orderOf_eq_one x)
    have he := hone.mpr ⟨hz, hx⟩
    simp [he] at h

def gEquiv : G ≃ Fin 64 × Fin 64 where
  toFun x := (x.z.toFin, x.a.toFin)
  invFun p := ⟨BitVec.ofFin p.1, BitVec.ofFin p.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

def pEquiv (c : E) : P c ≃ Fin 2 × (Fin 64 × Fin 64) where
  toFun x := (x.t.toFin, gEquiv x.g)
  invFun p := ⟨BitVec.ofFin p.1, gEquiv.symm p.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

instance : Finite G := Finite.of_injective gEquiv gEquiv.injective
instance (c : E) : Finite (P c) := Finite.of_injective (pEquiv c) (pEquiv c).injective

theorem g_card : Nat.card G = 64 ^ 2 := by
  rw [Nat.card_congr gEquiv]
  simp [pow_two]

theorem p_group (c : E) : IsPGroup 2 (P c) := IsPGroup.of_card (n := 13) (by
  rw [Nat.card_congr (pEquiv c)]
  norm_num [Nat.card_prod])

def centerGEquiv : Subgroup.center G ≃ Fin 64 where
  toFun x := x.val.z.toFin
  invFun z := ⟨⟨BitVec.ofFin z, 0⟩, (g_center _).mpr rfl⟩
  left_inv := fun ⟨⟨z, a⟩, h⟩ => by
    have ha : a = 0 := (g_center ⟨z, a⟩).mp h
    subst a
    rfl
  right_inv := fun _ => rfl

def scale : MulAut G where
  toFun x := ⟨mul 32 x.z, mul 2 x.a⟩
  invFun x := ⟨mul 63 x.z, mul 33 x.a⟩
  left_inv := by
    have h : ∀ a : E, mul 63 (mul 32 a) = a ∧ mul 33 (mul 2 a) = a := by decide +kernel
    intro ⟨z, a⟩
    change G.mk (mul 63 (mul 32 z)) (mul 33 (mul 2 a)) = G.mk z a
    rw [(h z).1, (h a).2]
  right_inv := by
    have h : ∀ a : E, mul 32 (mul 63 a) = a ∧ mul 2 (mul 33 a) = a := by decide +kernel
    intro ⟨z, a⟩
    change G.mk (mul 32 (mul 63 z)) (mul 2 (mul 33 a)) = G.mk z a
    rw [(h z).1, (h a).2]
  map_mul' := by
    intro x y
    change G.mk (mul 32 (x.z ^^^ y.z ^^^ twist x.a y.a)) (mul 2 (x.a ^^^ y.a)) =
      G.mk (mul 32 x.z ^^^ mul 32 y.z ^^^ twist (mul 2 x.a) (mul 2 y.a))
        (mul 2 x.a ^^^ mul 2 y.a)
    simp only [mul_add_right, scale_twist]

def orbit : Nat → E
  | 0 => 1
  | n + 1 => mul 32 (orbit n)

theorem scale_orbit (n : Nat) :
    (scale ^ n : MulAut G) (⟨1, 0⟩ : G) = ⟨orbit n, 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih]
    change G.mk (mul 32 (orbit n)) (mul 2 0#6) = _
    rw [mul_zero]
    rfl

set_option maxHeartbeats 3000000 in
theorem orbit_covers : ∀ z : E, z ≠ 0 → ∃ n : Fin 63, orbit n.val = z := by
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem suzuki : OMA.S_mo_298623.SuzukiTypeA G := by
  refine ⟨IsPGroup.of_card (n := 12) (by rw [g_card]; decide), ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨0, 1⟩, ⟨0, 2⟩, fun h => ?_⟩
    exact (show ¬ same (1 : E) 2 by decide) ((g_comm ⟨0, 1⟩ ⟨0, 2⟩).mp h)
  · refine ⟨⟨1, 0⟩, ⟨2, 0⟩, fun h => ?_, (involution _).mpr ⟨rfl, by decide⟩,
      (involution _).mpr ⟨rfl, by decide⟩⟩
    exact (show (1 : E) ≠ 2 by decide) (congrArg G.z h)
  · let H := Subgroup.zpowers scale
    refine ⟨H, Group.isSolvable_of_comm (G := H) (fun a b => mul_comm a b), ?_⟩
    have reach (x : G) (hx : orderOf x = 2) :
        ∃ f : H, (f : MulAut G) (⟨1, 0⟩ : G) = x := by
      obtain ⟨ha, hz⟩ := (involution x).mp hx
      obtain ⟨n, hn⟩ := orbit_covers x.z hz
      refine ⟨⟨scale ^ n.val, Subgroup.npow_mem_zpowers scale n.val⟩, ?_⟩
      change (scale ^ n.val : MulAut G) (⟨1, 0⟩ : G) = x
      rw [scale_orbit, hn, ← ha]
    intro a b ha hb
    obtain ⟨f, hf⟩ := reach a ha
    obtain ⟨g, hg⟩ := reach b hb
    refine ⟨g * f⁻¹, ?_⟩
    change ((g : MulAut G) * (f : MulAut G)⁻¹) a = b
    rw [MulAut.mul_apply, ← hf]
    change (g : MulAut G) ((f : MulAut G).symm ((f : MulAut G) ⟨1, 0⟩)) = b
    simpa only [MulEquiv.symm_apply_apply] using hg
  · rw [g_card, Nat.card_congr centerGEquiv, Nat.card_fin]

def cross (c a z : E) : Prop :=
  tr c (mul a (fourth z)) = tr c (mul z (sixteenth a))

instance (c a z : E) : Decidable (cross c a z) :=
  inferInstanceAs (Decidable (tr c (mul a (fourth z)) = tr c (mul z (sixteenth a))))

theorem cross_zero (c a : E) : cross c a 0 := by
  have h4 : fourth 0#6 = 0#6 := rfl
  change tr c (mul a (fourth 0#6)) = tr c (mul 0#6 (sixteenth a))
  simp only [h4, mul_zero, zero_mul]

theorem comm_central_lift {c : E} (x y : P c) (hy : y.g.a = 0) :
    x * y = y * x ↔ cross c x.g.a y.g.z := by
  have hxy := (Subgroup.mem_center_iff.mp ((g_center y.g).mpr hy)) x.g
  cases x with
  | mk t x =>
    cases y with
    | mk u y =>
      change P.mk (t ^^^ u ^^^ cocycle c x y) (x * y) =
        P.mk (u ^^^ t ^^^ cocycle c y x) (y * x) ↔ cross c x.a y.z
      change x * y = y * x at hxy
      simp only [P.mk.injEq, BitVec.xor_comm u t, xor_cancel, hxy, and_true]
      have h16 : sixteenth 0#6 = 0#6 := rfl
      simp [cocycle, cross, show y.a = 0#6 from hy, h16, mul_zero, zero_mul]

theorem square_comm {c : E} (x y : P c) :
    x * (y * y) = (y * y) * x ↔ cross c x.g.a (fifth y.g.a) := by
  have h : (y * y).g = ⟨fifth y.g.a, 0⟩ := g_square _
  have ha : (y * y).g.a = 0 := congrArg G.a h
  rw [comm_central_lift _ _ ha, h]

def separates (c : E) : Prop := ∀ z : E, z ≠ 0 → ∃ i : Fin 6, ¬ cross c (basis i) z

theorem separates_two : separates (2 : E) := by
  unfold separates
  decide +kernel

theorem separates_six : separates (6 : E) := by
  unfold separates
  decide +kernel

theorem p_center {c : E} (hc : separates c) (x : P c) :
    x ∈ Subgroup.center (P c) ↔ x.g = 1 := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have hg : x.g ∈ Subgroup.center G := by
      apply Subgroup.mem_center_iff.mpr
      intro y
      exact congrArg P.g ((Subgroup.mem_center_iff.mp hx) (⟨0,y⟩ : P c))
    have ha := (g_center x.g).mp hg
    have hz : x.g.z = 0 := by
      by_contra hn
      obtain ⟨i, hi⟩ := hc x.g.z hn
      exact hi ((comm_central_lift (⟨0, ⟨0, basis i⟩⟩ : P c) x ha).mp
        ((Subgroup.mem_center_iff.mp hx) _))
    cases x with
    | mk t g =>
      cases g
      change G.mk _ _ = G.mk 0 0
      rw [G.mk.injEq]
      exact ⟨hz, ha⟩
  · apply Subgroup.mem_center_iff.mpr
    intro y
    have ha : x.g.a = 0 := congrArg G.a hx
    have hz : x.g.z = 0 := congrArg G.z hx
    exact (comm_central_lift y x ha).mpr (hz ▸ cross_zero c y.g.a)

theorem center_ker {c : E} (hc : separates c) : Subgroup.center (P c) = (proj c).ker := by
  ext x
  exact p_center hc x

def centerPEquiv {c : E} (hc : separates c) : Subgroup.center (P c) ≃ Fin 2 where
  toFun x := x.val.t.toFin
  invFun t := ⟨⟨BitVec.ofFin t, 1⟩, (p_center hc _).mpr rfl⟩
  left_inv := fun ⟨⟨t, g⟩, h⟩ => by
    have hg : g = 1 := (p_center hc ⟨t, g⟩).mp h
    subst g
    rfl
  right_inv := fun _ => rfl

theorem p_center_card {c : E} (hc : separates c) : Nat.card (Subgroup.center (P c)) = 2 := by
  rw [Nat.card_congr (centerPEquiv hc), Nat.card_fin]

noncomputable def p_quot {c : E} (hc : separates c) : (P c ⧸ Subgroup.center (P c)) ≃* G :=
  (QuotientGroup.quotientMulEquivOfEq (center_ker hc)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (proj c) (proj_surj c))

-- The vector coordinate is the quotient of P by its second center.
-- Commutation in the first central quotient recognizes the K-lines.
theorem center_map {A B : Type} [Group A] [Group B] (e : A ≃* B) (x : A) :
    e x ∈ Subgroup.center B ↔ x ∈ Subgroup.center A := by
  simp only [Subgroup.mem_center_iff]
  constructor
  · intro h y
    exact e.injective (by simpa only [map_mul] using h (e y))
  · intro h y
    obtain ⟨z, rfl⟩ := e.surjective y
    simpa only [map_mul] using congrArg e (h z)

theorem projected_comm {c : E} (hc : separates c) (x y : P c) :
    same x.g.a y.g.a ↔ x * y * (y * x)⁻¹ ∈ Subgroup.center (P c) := by
  rw [p_center hc]
  change same (proj c x).a (proj c y).a ↔ proj c (x * y * (y * x)⁻¹) = 1
  simp only [map_mul, map_inv, mul_inv_eq_one]
  exact (g_comm _ _).symm

theorem same_map {c d : E} (hc : separates c) (hd : separates d) (e : P c ≃* P d)
    (x y : P c) : same (e x).g.a (e y).g.a ↔ same x.g.a y.g.a := by
  rw [projected_comm hd, projected_comm hc]
  simp only [← map_mul, ← map_inv, center_map]

theorem second_center {c : E} (x : P c) : (∀ y : P c, same y.g.a x.g.a) ↔ x.g.a = 0 := by
  rw [← g_center, Subgroup.mem_center_iff]
  simp only [g_comm]
  exact ⟨fun h y => h ⟨0,y⟩, fun h y => h y.g⟩

theorem vec_eq {c : E} (x y : P c) :
    x.g.a = y.g.a ↔ ∀ z : P c, same z.g.a (x * y⁻¹).g.a := by
  rw [second_center]
  exact BitVec.xor_eq_zero_iff.symm

theorem vec_eq_map {c d : E} (hc : separates c) (hd : separates d) (e : P c ≃* P d)
    (x y : P c) : (e x).g.a = (e y).g.a ↔ x.g.a = y.g.a := by
  rw [vec_eq, vec_eq, ← map_inv, ← map_mul]
  constructor
  · intro h z
    exact (same_map hc hd e z (x * y⁻¹)).mp (h (e z))
  · intro h z
    obtain ⟨w, rfl⟩ := e.surjective z
    exact (same_map hc hd e w (x * y⁻¹)).mpr (h w)

def lift (c a : E) : P c := ⟨0, ⟨0, a⟩⟩

def vecMap {c d : E} (e : P c ≃* P d) (a : E) : E := (e (lift c a)).g.a

theorem vecMap_apply {c d : E} (hc : separates c) (hd : separates d) (e : P c ≃* P d)
    (x : P c) : vecMap e x.g.a = (e x).g.a :=
  (vec_eq_map hc hd e (lift c x.g.a) x).mpr rfl

theorem vecMap_bijective {c d : E} (hc : separates c) (hd : separates d) (e : P c ≃* P d) :
    Function.Bijective (vecMap e) := by
  constructor
  · intro a b h
    exact (vec_eq_map hc hd e (lift c a) (lift c b)).mp h
  · intro a
    obtain ⟨x, hx⟩ := e.surjective (lift d a)
    exact ⟨x.g.a, by rw [vecMap_apply hc hd, hx]; rfl⟩

theorem vecMap_zero {c d : E} (e : P c ≃* P d) : vecMap e 0 = 0 :=
  congrArg (fun x : P d => x.g.a) (map_one e)

theorem vecMap_same {c d : E} (hc : separates c) (hd : separates d) (e : P c ≃* P d)
    (a b : E) : same (vecMap e a) (vecMap e b) ↔ same a b :=
  same_map hc hd e (lift c a) (lift c b)

theorem vecMap_cross {c d : E} (e : P c ≃* P d) (a b : E) :
    cross d (vecMap e a) (fifth (vecMap e b)) ↔ cross c a (fifth b) := by
  change cross d (e (lift c a)).g.a (fifth (e (lift c b)).g.a) ↔
    cross c (lift c a).g.a (fifth (lift c b).g.a)
  rw [← square_comm, ← square_comm]
  simp only [← map_mul, e.injective.eq_iff]

def line (a : E) (i : Fin 3) : E :=
  if i.val = 0 then a else if i.val = 1 then mul a 58 else mul a 59

def rep (a : E) : E :=
  BitVec.ofNat 6 (min a.toNat (min (mul a 58).toNat (mul a 59).toNat))

set_option maxHeartbeats 3000000 in
theorem line_spec : ∀ a b : E, a ≠ 0 → b ≠ 0 →
    (same a b ↔ ∃ i : Fin 3, line a i = b) := by
  decide +kernel

theorem line_nonzero : ∀ a : E, a ≠ 0 → ∀ i : Fin 3, line a i ≠ 0 := by
  decide +kernel

theorem rep_line : ∀ a : E, ∀ i : Fin 3, rep (line a i) = rep a := by
  decide +kernel

theorem rep_mem : ∀ a : E, ∃ i : Fin 3, line a i = rep a := by
  decide +kernel

theorem rep_same (a b : E) (ha : a ≠ 0) (hb : b ≠ 0) :
    same a b ↔ rep a = rep b := by
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := (line_spec a b ha hb).mp h
    exact (rep_line a i).symm
  · intro h
    -- The three nonzero scalar multiples of any representative form its line.
    have back : ∀ x : E, x ≠ 0 → ∃ i : Fin 3, line (rep x) i = x := by decide +kernel
    have reorder : ∀ x : E, x ≠ 0 → ∀ i j : Fin 3,
        ∃ k : Fin 3, line (line x i) j = line x k := by decide +kernel
    obtain ⟨i, hi⟩ := rep_mem a
    obtain ⟨j, hj⟩ := back b hb
    obtain ⟨k, hk⟩ := reorder a ha i j
    exact (line_spec a b ha hb).mpr ⟨k, by rw [← hk, hi, h, hj]⟩

def labels : List E :=
  [1,2,3,4,5,6,7,8,9,10,11,12,15,16,19,21,22,24,27,29,30]

abbrev V := Fin 21
def label (v : V) : E := labels.get v
def index (a : E) : V := Fin.ofNat 21 (labels.idxOf (rep a))

theorem label_index : ∀ a : E, a ≠ 0 → label (index a) = rep a := by decide +kernel
theorem index_label : ∀ v : V, index (label v) = v := by decide +kernel
theorem label_nonzero : ∀ v : V, label v ≠ 0 := by decide +kernel
theorem rep_label : ∀ v : V, rep (label v) = label v := by decide +kernel

theorem same_index (a : E) (ha : a ≠ 0) : same (label (index a)) a := by
  apply (rep_same _ _ (label_nonzero _) ha).mpr
  rw [rep_label, label_index a ha]

theorem same_label (v w : V) : same (label v) (label w) ↔ v = w := by
  rw [rep_same _ _ (label_nonzero _) (label_nonzero _), rep_label, rep_label]
  exact ⟨fun h => by simpa only [index_label] using congrArg index h, congrArg label⟩

def edge (c : E) (v w : V) : Prop :=
  v ≠ w ∧ ∀ i j : Fin 3, cross c (line (label v) i) (fifth (line (label w) j))

instance (c : E) (v w : V) : Decidable (edge c v w) :=
  inferInstanceAs (Decidable (_ ∧ ∀ i j : Fin 3, cross c (line (label v) i) (fifth (line (label w) j))))

def allCross (c a b : E) : Prop :=
  ∀ x y : E, x ≠ 0 → y ≠ 0 → same a x → same b y → cross c x (fifth y)

theorem edge_iff (c : E) (v w : V) :
    edge c v w ↔ v ≠ w ∧ allCross c (label v) (label w) := by
  refine and_congr_right fun _ => ?_
  constructor
  · intro h x y hx hy hax hby
    obtain ⟨i, rfl⟩ := (line_spec (label v) x (label_nonzero _) hx).mp hax
    obtain ⟨j, rfl⟩ := (line_spec (label w) y (label_nonzero _) hy).mp hby
    exact h i j
  · intro h i j
    have hi := line_nonzero (label v) (label_nonzero _) i
    have hj := line_nonzero (label w) (label_nonzero _) j
    exact h _ _ hi hj ((line_spec _ _ (label_nonzero _) hi).mpr ⟨i, rfl⟩)
      ((line_spec _ _ (label_nonzero _) hj).mpr ⟨j, rfl⟩)

theorem allCross_congr (c a a' b b' : E) (ha : a ≠ 0) (ha' : a' ≠ 0)
    (hb : b ≠ 0) (hb' : b' ≠ 0) (haa : same a a') (hbb : same b b') :
    allCross c a b ↔ allCross c a' b' := by
  have hra := (rep_same a a' ha ha').mp haa
  have hrb := (rep_same b b' hb hb').mp hbb
  unfold allCross
  constructor <;> intro h x y hx hy hax hby
  · apply h x y hx hy
    · rw [rep_same a x ha hx, hra, ← rep_same a' x ha' hx]
      exact hax
    · rw [rep_same b y hb hy, hrb, ← rep_same b' y hb' hy]
      exact hby
  · apply h x y hx hy
    · rw [rep_same a' x ha' hx, ← hra, ← rep_same a x ha hx]
      exact hax
    · rw [rep_same b' y hb' hy, ← hrb, ← rep_same b y hb hy]
      exact hby

theorem nonzero_map {c d : E} (hc : separates c) (hd : separates d) (e : P c ≃* P d)
    (a : E) : vecMap e a ≠ 0 ↔ a ≠ 0 := by
  apply not_congr
  calc
    vecMap e a = 0 ↔ vecMap e a = vecMap e 0 := by rw [vecMap_zero e]
    _ ↔ a = 0 := (vecMap_bijective hc hd e).1.eq_iff

theorem allCross_map {c d : E} (hc : separates c) (hd : separates d) (e : P c ≃* P d)
    (a b : E) : allCross d (vecMap e a) (vecMap e b) ↔ allCross c a b := by
  constructor
  · intro h x y hx hy hax hby
    apply (vecMap_cross e x y).mp
    exact h _ _ ((nonzero_map hc hd e x).mpr hx) ((nonzero_map hc hd e y).mpr hy)
      ((vecMap_same hc hd e a x).mpr hax) ((vecMap_same hc hd e b y).mpr hby)
  · intro h x y hx hy hax hby
    obtain ⟨x', rfl⟩ := (vecMap_bijective hc hd e).2 x
    obtain ⟨y', rfl⟩ := (vecMap_bijective hc hd e).2 y
    apply (vecMap_cross e x' y').mpr
    exact h _ _ ((nonzero_map hc hd e x').mp hx) ((nonzero_map hc hd e y').mp hy)
      ((vecMap_same hc hd e a x').mp hax) ((vecMap_same hc hd e b y').mp hby)

def vertexMap {c d : E} (e : P c ≃* P d) (v : V) : V := index (vecMap e (label v))

theorem vertexMap_injective {c d : E} (hc : separates c) (hd : separates d) (e : P c ≃* P d) :
    Function.Injective (vertexMap e) := by
  intro v w h
  have hv := (nonzero_map hc hd e (label v)).mpr (label_nonzero v)
  have hw := (nonzero_map hc hd e (label w)).mpr (label_nonzero w)
  have hh := congrArg label h
  change label (index (vecMap e (label v))) = label (index (vecMap e (label w))) at hh
  rw [label_index _ hv, label_index _ hw] at hh
  exact (same_label v w).mp ((vecMap_same hc hd e _ _).mp ((rep_same _ _ hv hw).mpr hh))

theorem edge_map {c d : E} (hc : separates c) (hd : separates d) (e : P c ≃* P d) (v w : V) :
    edge d (vertexMap e v) (vertexMap e w) ↔ edge c v w := by
  rw [edge_iff, edge_iff]
  refine and_congr (not_congr (vertexMap_injective hc hd e).eq_iff) ?_
  have hv := (nonzero_map hc hd e (label v)).mpr (label_nonzero v)
  have hw := (nonzero_map hc hd e (label w)).mpr (label_nonzero w)
  exact (allCross_congr d _ _ _ _ (label_nonzero _) hv (label_nonzero _) hw
      (same_index _ hv) (same_index _ hw)).trans (allCross_map hc hd e _ _)

abbrev Triple := V × V × V

def triangle (c : E) (t : Triple) : Prop :=
  edge c t.1 t.2.1 ∧ edge c t.2.1 t.2.2 ∧ edge c t.2.2 t.1

instance (c : E) (t : Triple) : Decidable (triangle c t) :=
  inferInstanceAs (Decidable (edge c t.1 t.2.1 ∧ edge c t.2.1 t.2.2 ∧ edge c t.2.2 t.1))

noncomputable def triangleEquiv {c d : E} (hc : separates c) (hd : separates d) (e : P c ≃* P d) :
    Subtype (triangle c) ≃ Subtype (triangle d) := by
  let q := Equiv.ofBijective (vertexMap e) (vertexMap_injective hc hd e).bijective_of_finite
  refine Equiv.subtypeEquiv (q.prodCongr (q.prodCongr q)) (fun t => ?_)
  change triangle c t ↔ triangle d (vertexMap e t.1, vertexMap e t.2.1, vertexMap e t.2.2)
  simp only [triangle, edge_map hc hd]

-- The universal commutation test is the vanishing of the F₆₄/F₄ trace.
def relativeEdge (c : E) (v w : V) : Prop :=
  let d := c ^^^ sixteenth c
  let u := mul d (mul (sixteenth (label v)) (fifth (label w)))
  v ≠ w ∧ u ^^^ fourth u ^^^ sixteenth u = 0

instance (c : E) (v w : V) : Decidable (relativeEdge c v w) := by
  unfold relativeEdge
  infer_instance

def rowsTwo : List (List V) :=
  [[2,6,17,20], [2,5,15,19], [4,8,13,16], [0,5,8,11], [0,12,15,18],
   [4,6,9,14], [7,8,10,15], [1,4,11,17], [14,17,18,19], [1,8,12,20],
   [3,4,19,20], [2,9,10,18], [2,3,7,14], [3,9,15,17], [0,1,10,13],
   [11,14,16,20], [0,7,9,19], [5,10,12,16], [1,3,6,16], [6,11,12,13],
   [5,7,13,18]]

def rowsSix : List (List V) :=
  [[1,10,13,14], [3,6,16,18], [1,5,15,19], [2,7,12,14], [5,6,9,14],
   [0,3,8,11], [0,2,17,20], [5,13,18,20], [2,4,13,16], [2,10,11,18],
   [5,12,16,17], [1,4,7,17], [1,8,9,20], [6,11,12,19], [8,17,18,19],
   [6,7,8,10], [11,14,15,20], [3,9,13,15], [0,4,12,15], [0,7,9,16],
   [3,4,10,19]]

def rowEdge (rows : List (List V)) (v w : V) : Prop := w ∈ rows[v.val]?.getD []
instance (rows : List (List V)) (v w : V) : Decidable (rowEdge rows v w) := by
  unfold rowEdge
  infer_instance

set_option maxHeartbeats 5000000 in
theorem table_two : ∀ v w : V, (edge 2 v w ↔ relativeEdge 2 v w) ∧
    (relativeEdge 2 v w ↔ rowEdge rowsTwo v w) := by
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem table_six : ∀ v w : V, (edge 6 v w ↔ relativeEdge 6 v w) ∧
    (relativeEdge 6 v w ↔ rowEdge rowsSix v w) := by
  decide +kernel

def rowTriangle (rows : List (List V)) (t : Triple) : Prop :=
  rowEdge rows t.1 t.2.1 ∧ rowEdge rows t.2.1 t.2.2 ∧ rowEdge rows t.2.2 t.1

instance (rows : List (List V)) (t : Triple) : Decidable (rowTriangle rows t) := by
  unfold rowTriangle
  infer_instance

theorem count_eq_rows (c : E) (rows : List (List V))
    (h : ∀ v w : V, edge c v w ↔ rowEdge rows v w) :
    Nat.card (Subtype (triangle c)) = (Finset.univ.filter (rowTriangle rows)).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, triangle, rowTriangle, h]

set_option maxHeartbeats 5000000 in
theorem count_two : Nat.card (Subtype (triangle (2 : E))) = 63 := by
  rw [count_eq_rows 2 rowsTwo (fun v w => (table_two v w).1.trans (table_two v w).2)]
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem count_six : Nat.card (Subtype (triangle (6 : E))) = 147 := by
  rw [count_eq_rows 6 rowsSix (fun v w => (table_six v w).1.trans (table_six v w).2)]
  decide +kernel

theorem not_iso : ¬ Nonempty (P (2 : E) ≃* P (6 : E)) := by
  rintro ⟨e⟩
  have h := Nat.card_congr (triangleEquiv separates_two separates_six e)
  rw [count_two, count_six] at h
  contradiction

end SuzukiCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298623.main) := by
  intro h
  open SuzukiCounterexample in
  exact not_iso (h G (P (2 : E)) (P (6 : E)) suzuki (p_group 2) (p_group 6)
    (p_center_card separates_two) (p_center_card separates_six)
    ⟨p_quot separates_two⟩ ⟨p_quot separates_six⟩)
