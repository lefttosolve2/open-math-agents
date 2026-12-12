import OMAStatements.S_mo_404499
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.Fin

/-
Crux

For every G : GroupData and a b : G.Carrier, assume gPow G a 4 = G.one,
gPow G b 3 = G.one, and
  G.mul (gPow G a 2) (G.mul (G.mul b a) b) =
    G.mul (G.mul (G.mul b a) b) (gPow G a 2).
With x := G.mul (G.inv a) b, y := G.mul b (G.inv a), and
z := G.mul (G.mul a b) (G.inv (gPow G a 2)), the following all hold.
  G.mul (G.mul x y) z = a
  G.mul (G.mul x y) x = G.mul (G.mul y x) y
  G.mul (G.mul y z) y = G.mul (G.mul z y) z
  G.mul x z = G.mul z x
-/

open OMA.S_mo_404499

local instance (G : GroupData) : Group G.Carrier where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.mul_left_inv

private theorem gPow_eq_pow (G : GroupData) (x : G.Carrier) (n : Nat) :
    gPow G x n = x ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change G.mul (gPow G x n) x = x ^ (n + 1)
    rw [ih, pow_succ]
    rfl

private theorem orb4_comm_iff (G : GroupData) (a b : G.Carrier) (h : a ^ 4 = b ^ 3) :
    let x := a⁻¹ * b
    let z := a * b * (a ^ 2)⁻¹
    x * z = z * x ↔ a ^ 2 * (b * a * b) = (b * a * b) * a ^ 2 := by
  let x := a⁻¹ * b
  let z := a * b * (a ^ 2)⁻¹
  change x * z = z * x ↔ _
  -- The same left and right factors convert both multiplication orders.
  have hl : a * (x * z) * a ^ 4 = (b * a * b) * a ^ 2 := by
    dsimp [x, z]
    group
  have hr : a * (z * x) * a ^ 4 = a ^ 2 * (b * a * b) := calc
    _ = a ^ 2 * b * a * (a ^ 4)⁻¹ * b * a ^ 4 := by
      dsimp [x, z]
      simp only [pow_two]
      group
    _ = a ^ 2 * b * a * (b ^ 3)⁻¹ * b * b ^ 3 := by rw [h]
    _ = _ := by group
  constructor
  · intro hc
    rw [← hl, ← hr, hc]
  · intro hc
    apply mul_left_cancel (a := a)
    apply mul_right_cancel (b := a ^ 4)
    rw [hl, hr, hc]

private theorem reconstruct4 (G : GroupData) (a b : G.Carrier)
    (ha : a ^ 4 = 1) (hb : b ^ 3 = 1)
    (hc : a ^ 2 * (b * a * b) = (b * a * b) * a ^ 2) :
    let x := a⁻¹ * b
    let y := b * a⁻¹
    let z := a * b * (a ^ 2)⁻¹
    x * y * z = a ∧
      x * y * x = y * x * y ∧
      y * z * y = z * y * z ∧ x * z = z * x := by
  let x := a⁻¹ * b
  let y := b * a⁻¹
  let z := a * b * (a ^ 2)⁻¹
  have hp : x * y * z = a := calc
    _ = a⁻¹ * b ^ 3 * (a ^ 2)⁻¹ := by
      dsimp [x, y, z]
      simp only [pow_succ, pow_zero, one_mul]
      group
    _ = a⁻¹ * (a ^ 2)⁻¹ := by rw [hb, mul_one]
    _ = (a ^ 4)⁻¹ * a := by group
    _ = a := by rw [ha, inv_one, one_mul]
  have hx : a * x = y * a := by
    dsimp [x, y]
    group
  have hy : a * y = z * a := by
    dsimp [y, z]
    group
  have hxz : x * z = z * x := (orb4_comm_iff G a b (ha.trans hb.symm)).2 hc
  -- Substitute a = xyz in the two shift identities and cancel the end factors.
  refine ⟨hp, ?_, ?_, hxz⟩
  · apply mul_right_cancel (b := z)
    calc
      x * y * x * z = x * y * (x * z) := by rw [mul_assoc (x * y)]
      _ = (x * y * z) * x := by rw [hxz, ← mul_assoc]
      _ = y * (x * y * z) := by rw [hp, hx]
      _ = y * x * y * z := by simp only [mul_assoc]
  · apply mul_left_cancel (a := x)
    calc
      x * (y * z * y) = (x * y * z) * y := by simp only [mul_assoc]
      _ = z * (x * y * z) := by rw [hp, hy]
      _ = (z * x) * (y * z) := by simp only [mul_assoc]
      _ = x * (z * y * z) := by rw [← hxz]; simp only [mul_assoc]

private theorem arithmetic : ∀ n p : Nat, 3 ≤ n → 2 ≤ p →
    (n * p < 2 * (n + p) ↔ (n - 2) * (p - 2) < 4) ∧
    (n = 3 → (n * p < 2 * (n + p) ↔ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5)) ∧
    (n = 4 → (n * p < 2 * (n + p) ↔ p = 2 ∨ p = 3)) ∧
    (n = 5 → (n * p < 2 * (n + p) ↔ p = 2 ∨ p = 3)) ∧
    (6 ≤ n → (n * p < 2 * (n + p) ↔ p = 2)) := by
  intro n p hn hp
  have hn' : (n - 2) + 2 = n := Nat.sub_add_cancel (by omega)
  have hp' : (p - 2) + 2 = p := Nat.sub_add_cancel hp
  have hprod : n * p + 4 = (n - 2) * (p - 2) + 2 * (n + p) := calc
    _ = ((n - 2) + 2) * ((p - 2) + 2) + 4 := by rw [hn', hp']
    _ = (n - 2) * (p - 2) + 2 * (((n - 2) + 2) + ((p - 2) + 2)) := by ring
    _ = _ := by rw [hn', hp']
  have hiff : n * p < 2 * (n + p) ↔ (n - 2) * (p - 2) < 4 := by omega
  refine ⟨hiff, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [hiff, h]
    change 1 * (p - 2) < 4 ↔ _
    omega
  · intro h
    rw [hiff, h]
    change 2 * (p - 2) < 4 ↔ _
    omega
  · intro h
    rw [hiff, h]
    change 3 * (p - 2) < 4 ↔ _
    omega
  · intro hn6
    rw [hiff]
    constructor
    · intro h
      by_contra hne
      have hbound := Nat.mul_le_mul (show 4 ≤ n - 2 by omega) (show 1 ≤ p - 2 by omega)
      omega
    · rintro rfl
      simp

private theorem square_comm (G : GroupData) (d x y : G.Carrier)
    (hx : d * x = y * d) (hy : d * y = x * d) :
    (d * d) * x = x * (d * d) := calc
  _ = d * (d * x) := mul_assoc d d x
  _ = (d * y) * d := by rw [hx, mul_assoc]
  _ = _ := by rw [hy, mul_assoc]

private theorem braid_swap (G : GroupData) (x y : G.Carrier)
    (h : x * y * x = y * x * y) :
    let d := x * y * x
    d * x = y * d ∧ d * y = x * d := by
  dsimp
  constructor
  · calc
      _ = (y * x * y) * x := congrArg (· * x) h
      _ = _ := by simp only [mul_assoc]
  · calc
      _ = x * (y * x * y) := by simp only [mul_assoc]
      _ = _ := congrArg (x * ·) h.symm

private theorem b4_shift (G : GroupData) (r : B4Rep G) :
    let a := r.s1 * r.s2 * r.s3
    a * r.s1 = r.s2 * a ∧ a * r.s2 = r.s3 * a := by
  let x := r.s1
  let y := r.s2
  let z := r.s3
  let a := x * y * z
  have h12 : x * y * x = y * x * y := r.braid12
  have h23 : y * z * y = z * y * z := r.braid23
  have h13 : x * z = z * x := r.comm13
  change a * x = y * a ∧ a * y = z * a
  constructor
  · calc
      a * x = (x * y) * (z * x) := mul_assoc (x * y) z x
      _ = (x * y * x) * z := by rw [← h13]; simp only [mul_assoc]
      _ = y * a := by rw [h12]; simp only [a, mul_assoc]
  · calc
      a * y = x * (y * z * y) := by simp only [a, mul_assoc]
      _ = x * (z * y * z) := by rw [h23]
      _ = (x * z) * (y * z) := by simp only [mul_assoc]
      _ = z * a := by rw [h13]; simp only [a, mul_assoc]

private theorem b4_coordinates (G : GroupData) (r : B4Rep G) :
    let a := r.s1 * r.s2 * r.s3
    let b := a * r.s1
    r.s1 = a⁻¹ * b ∧ r.s2 = b * a⁻¹ ∧ r.s3 = a * b * (a ^ 2)⁻¹ := by
  let x := r.s1
  let y := r.s2
  let z := r.s3
  let a := x * y * z
  let b := a * x
  have ⟨hx, hy⟩ : a * x = y * a ∧ a * y = z * a := b4_shift G r
  change x = a⁻¹ * b ∧ y = b * a⁻¹ ∧ z = a * b * (a ^ 2)⁻¹
  have hxb : x = a⁻¹ * b := by dsimp only [b]; group
  have hyb : y = b * a⁻¹ := calc
    _ = (y * a) * a⁻¹ := by group
    _ = _ := by rw [← hx]
  refine ⟨hxb, hyb, ?_⟩
  calc
    z = (z * a) * a⁻¹ := by group
    _ = (a * y) * a⁻¹ := by rw [← hy]
    _ = _ := by rw [hyb]; simp only [pow_two]; group

private theorem b4_twist_comm (G : GroupData) (r : B4Rep G) :
    let Δ := b4HalfTwist r
    Δ * r.s1 = r.s3 * Δ ∧
      Δ * r.s2 = r.s2 * Δ ∧
      Δ * r.s3 = r.s1 * Δ ∧
      b4FullTwist r * r.s1 = r.s1 * b4FullTwist r ∧
      b4FullTwist r * r.s2 = r.s2 * b4FullTwist r ∧
      b4FullTwist r * r.s3 = r.s3 * b4FullTwist r := by
  let x := r.s1
  let y := r.s2
  let z := r.s3
  let a := x * y * z
  let d := x * y * x
  let Δ := b4HalfTwist r
  have h23 : y * z * y = z * y * z := r.braid23
  have h13 : x * z = z * x := r.comm13
  have shift : a * x = y * a ∧ a * y = z * a := b4_shift G r
  have hax : a * x = y * a := shift.1
  have hay : a * y = z * a := shift.2
  have swap : d * x = y * d ∧ d * y = x * d := braid_swap G x y r.braid12
  have hdx : d * x = y * d := swap.1
  have hdy : d * y = x * d := swap.2
  have hΔ : Δ = a * d := by
    change a * x * y * x = a * (x * y * x)
    simp only [mul_assoc]
  have hΔ' : Δ = d * z * y * x := by
    change (x * y * z * x) * y * x = (x * y * x * z) * y * x
    rw [mul_assoc (x * y) z x, ← h13, ← mul_assoc]
  have hΔx : Δ * x = z * Δ := calc
    _ = a * (d * x) := by rw [hΔ, mul_assoc]
    _ = (a * y) * d := by rw [hdx, mul_assoc a y d]
    _ = _ := by rw [hay, hΔ, mul_assoc]
  have hΔy : Δ * y = y * Δ := calc
    _ = a * (d * y) := by rw [hΔ, mul_assoc]
    _ = (a * x) * d := by rw [hdy, mul_assoc a x d]
    _ = _ := by rw [hax, hΔ, mul_assoc]
  have hΔz : Δ * z = x * Δ := calc
    _ = d * (z * y * z) * x := by
      rw [hΔ', mul_assoc (d * z * y) x z, h13]
      simp only [mul_assoc]
    _ = (d * y) * (z * y * x) := by rw [← h23]; simp only [mul_assoc]
    _ = _ := by rw [hdy, hΔ']; simp only [mul_assoc]
  exact ⟨hΔx, hΔy, hΔz, square_comm G Δ x z hΔx hΔz,
    square_comm G Δ y y hΔy hΔy, square_comm G Δ z x hΔz hΔx⟩

private theorem b4_twist_powers (G : GroupData) (r : B4Rep G) :
    let a := r.s1 * r.s2 * r.s3
    let b := a * r.s1
    a ^ 4 = b4FullTwist r ∧ b ^ 3 = b4FullTwist r ∧
      a ^ 2 * (b * a * b) = (b * a * b) * a ^ 2 := by
  let x := r.s1
  let y := r.s2
  let z := r.s3
  let a := x * y * z
  let b := a * x
  let Δ := b4HalfTwist r
  have coordinates : x = a⁻¹ * b ∧ y = b * a⁻¹ ∧ z = a * b * (a ^ 2)⁻¹ :=
    b4_coordinates G r
  have hxb : x = a⁻¹ * b := coordinates.1
  have hyb : y = b * a⁻¹ := coordinates.2.1
  have hzb : z = a * b * (a ^ 2)⁻¹ := coordinates.2.2
  have hba : b ^ 3 = a ^ 4 := calc
    _ = a * ((a⁻¹ * b) * (b * a⁻¹) * (a * b * (a ^ 2)⁻¹)) * a ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul]
      group
    _ = a * (x * y * z) * a ^ 2 := by rw [← hxb, ← hyb, ← hzb]
    _ = _ := by change a * a * a ^ 2 = a ^ 4; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have hΔb : Δ = b ^ 2 * (a ^ 2)⁻¹ * b := calc
    _ = b * y * x := rfl
    _ = b * (b * a⁻¹) * (a⁻¹ * b) := by rw [hyb, hxb]
    _ = _ := by simp only [pow_two]; group
  have hfull : b4FullTwist r = b ^ 3 := calc
    _ = Δ * Δ := rfl
    _ = b ^ 2 * (a ^ 2)⁻¹ * b ^ 3 * (a ^ 2)⁻¹ * b := by
      rw [hΔb]
      simp only [pow_succ, pow_zero, one_mul]
      group
    _ = b ^ 2 * (a ^ 2)⁻¹ * a ^ 4 * (a ^ 2)⁻¹ * b := by rw [hba]
    _ = _ := by simp only [pow_succ, pow_zero, one_mul]; group
  have hc : a ^ 2 * (b * a * b) = (b * a * b) * a ^ 2 := by
    apply (orb4_comm_iff G a b hba.symm).1
    rw [← hxb, ← hzb]
    exact r.comm13
  exact ⟨hba.symm.trans hfull.symm, hfull.symm, hc⟩

private theorem b3_properties (G : GroupData) (r : B3Rep G) :
    b3FullTwist r = (r.s1 * r.s2 * r.s1) ^ 2 ∧
      b3FullTwist r * r.s1 = r.s1 * b3FullTwist r ∧
      b3FullTwist r * r.s2 = r.s2 * b3FullTwist r := by
  let x := r.s1
  let y := r.s2
  let d := x * y * x
  have h : x * y * x = y * x * y := r.braid12
  have swap : d * x = y * d ∧ d * y = x * d := braid_swap G x y h
  have htw : b3FullTwist r = d * d := calc
    _ = (x * y) ^ 3 := gPow_eq_pow G (x * y) 3
    _ = (x * y * x) * (y * x * y) := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = _ := congrArg (d * ·) h.symm
  change b3FullTwist r = d ^ 2 ∧ b3FullTwist r * x = x * b3FullTwist r ∧
    b3FullTwist r * y = y * b3FullTwist r
  rw [htw, pow_two]
  exact ⟨rfl, square_comm G d x y swap.1 swap.2, square_comm G d y x swap.2 swap.1⟩

private def toOrb3 (G : GroupData) (r : B3CentralRep G) : Orb3Rep G where
  a := r.s1 * r.s2 * r.s1
  b := r.s1 * r.s2
  ha2 := by
    rw [gPow_eq_pow, ← (b3_properties G r.toB3Rep).1]
    exact r.twist_one
  hb3 := r.twist_one

private def fromOrb3 (G : GroupData) (o : Orb3Rep G) : B3CentralRep G := by
  let a := o.a
  let b := o.b
  let x := b⁻¹ * a
  let y := a⁻¹ * b ^ 2
  have ha : a ^ 2 = 1 := (gPow_eq_pow G a 2).symm.trans o.ha2
  have hb : b ^ 3 = 1 := (gPow_eq_pow G b 3).symm.trans o.hb3
  have hxy : x * y = b := by dsimp only [x, y]; group
  have hleft : (x * y) * x = a := by rw [hxy]; dsimp only [x]; group
  have hright : (y * x) * y = a := calc
    _ = y * (x * y) := mul_assoc y x y
    _ = a⁻¹ * b ^ 3 := by
      rw [hxy, pow_succ b 2]
      exact mul_assoc (a⁻¹) (b ^ 2) b
    _ = a⁻¹ := by rw [hb, mul_one]
    _ = a⁻¹ * a ^ 2 := by rw [ha, mul_one]
    _ = a := by group
  refine ⟨⟨x, y, hleft.trans hright.symm⟩, ?_⟩
  change gPow G (x * y) 3 = G.one
  rw [hxy]
  exact o.hb3

private theorem b3Central_ext {G : GroupData} {r s : B3CentralRep G}
    (hx : r.s1 = s.s1) (hy : r.s2 = s.s2) : r = s := by
  cases r with
  | mk r hr =>
    cases s with
    | mk s hs =>
      cases r
      cases s
      congr

private theorem orb3_ext {G : GroupData} {o p : Orb3Rep G}
    (ha : o.a = p.a) (hb : o.b = p.b) : o = p := by
  cases o
  cases p
  congr

private theorem from_toOrb3 (G : GroupData) (r : B3CentralRep G) :
    fromOrb3 G (toOrb3 G r) = r := by
  apply b3Central_ext
  · change (r.s1 * r.s2)⁻¹ * (r.s1 * r.s2 * r.s1) = r.s1
    group
  · change (r.s1 * r.s2 * r.s1)⁻¹ * (r.s1 * r.s2) ^ 2 = r.s2
    simp only [pow_two]
    group

private theorem to_fromOrb3 (G : GroupData) (o : Orb3Rep G) :
    toOrb3 G (fromOrb3 G o) = o := by
  apply orb3_ext
  · change (o.b⁻¹ * o.a) * (o.a⁻¹ * o.b ^ 2) * (o.b⁻¹ * o.a) = o.a
    group
  · change (o.b⁻¹ * o.a) * (o.a⁻¹ * o.b ^ 2) = o.b
    group

private def toOrb4 (G : GroupData) (r : B4CentralRep G) : Orb4Rep G := by
  let a := r.s1 * r.s2 * r.s3
  let b := a * r.s1
  have htw : b4FullTwist r.toB4Rep = G.one := r.twist_one
  have h := b4_twist_powers G r.toB4Rep
  refine ⟨a, b, ?_, ?_, ?_⟩
  · rw [gPow_eq_pow]
    exact h.1.trans htw
  · rw [gPow_eq_pow]
    exact h.2.1.trans htw
  · rw [gPow_eq_pow]
    exact h.2.2

private def fromOrb4 (G : GroupData) (o : Orb4Rep G) : B4CentralRep G := by
  let a := o.a
  let b := o.b
  let x := a⁻¹ * b
  let y := b * a⁻¹
  let z := a * b * (a ^ 2)⁻¹
  have ha : a ^ 4 = 1 := (gPow_eq_pow G a 4).symm.trans o.ha4
  have hb : b ^ 3 = 1 := (gPow_eq_pow G b 3).symm.trans o.hb3
  have hc := o.hcomm
  rw [gPow_eq_pow] at hc
  have h : x * y * z = a ∧ x * y * x = y * x * y ∧
      y * z * y = z * y * z ∧ x * z = z * x := reconstruct4 G a b ha hb hc
  let r : B4Rep G := ⟨x, y, z, h.2.1, h.2.2.1, h.2.2.2⟩
  refine ⟨r, ?_⟩
  change b4FullTwist r = G.one
  have htw : (x * y * z) ^ 4 = b4FullTwist r := (b4_twist_powers G r).1
  rw [← htw, h.1]
  exact ha

private theorem b4Central_ext {G : GroupData} {r s : B4CentralRep G}
    (hx : r.s1 = s.s1) (hy : r.s2 = s.s2) (hz : r.s3 = s.s3) : r = s := by
  cases r with
  | mk r hr =>
    cases s with
    | mk s hs =>
      cases r
      cases s
      congr

private theorem orb4_ext {G : GroupData} {o p : Orb4Rep G}
    (ha : o.a = p.a) (hb : o.b = p.b) : o = p := by
  cases o
  cases p
  congr

private theorem from_toOrb4 (G : GroupData) (r : B4CentralRep G) :
    fromOrb4 G (toOrb4 G r) = r := by
  have h := b4_coordinates G r.toB4Rep
  exact b4Central_ext h.1.symm h.2.1.symm h.2.2.symm

private theorem to_fromOrb4 (G : GroupData) (o : Orb4Rep G) :
    toOrb4 G (fromOrb4 G o) = o := by
  let a := o.a
  let b := o.b
  let x := a⁻¹ * b
  have ha : a ^ 4 = 1 := (gPow_eq_pow G a 4).symm.trans o.ha4
  have hb : b ^ 3 = 1 := (gPow_eq_pow G b 3).symm.trans o.hb3
  have hc := o.hcomm
  rw [gPow_eq_pow] at hc
  have hp : (toOrb4 G (fromOrb4 G o)).a = a := (reconstruct4 G a b ha hb hc).1
  apply orb4_ext hp
  change (toOrb4 G (fromOrb4 G o)).a * x = b
  rw [hp]
  dsimp only [x]
  group

private def swap4 (i j : Fin 4) : Perm4 :=
  let e := Equiv.swap i j
  ⟨e.toFun, e.invFun, e.left_inv, e.right_inv⟩

private theorem perm4_ext {p q : Perm4} (h : ∀ i, p.toFun i = q.toFun i) : p = q := by
  have hi (i : Fin 4) : p.invFun i = q.invFun i := calc
    _ = p.invFun (q.toFun (q.invFun i)) := by rw [q.right_inv]
    _ = p.invFun (p.toFun (q.invFun i)) := by rw [h]
    _ = _ := p.left_inv _
  cases p
  cases q
  congr 1
  · exact funext h
  · exact funext hi

private theorem sym4_example :
    ∃ r : B4CentralRep sym4Group,
      gPow sym4Group r.s1 2 = sym4Group.one ∧
      r.s1 ≠ sym4Group.one ∧
      gPow sym4Group (sym4Group.mul (sym4Group.mul r.s1 r.s2) r.s3) 2 ≠ sym4Group.one := by
  let r : B4CentralRep sym4Group :=
    { s1 := swap4 0 1
      s2 := swap4 1 2
      s3 := swap4 2 3
      braid12 := by
        apply perm4_ext
        decide
      braid23 := by
        apply perm4_ext
        decide
      comm13 := by
        apply perm4_ext
        decide
      twist_one := by
        apply perm4_ext
        decide }
  refine ⟨r, ?_, ?_, ?_⟩
  · apply perm4_ext
    decide
  · intro h
    have h0 := congrArg (fun p : Perm4 => p.toFun 0) h
    change (1 : Fin 4) = 0 at h0
    exact (by decide : (1 : Fin 4) ≠ 0) h0
  · intro h
    have h0 := congrArg (fun p : Perm4 => p.toFun 0) h
    change (2 : Fin 4) = 0 at h0
    exact (by decide : (2 : Fin 4) ≠ 0) h0

theorem OMA.solution : type_of% @OMA.S_mo_404499.main := by
  refine ⟨arithmetic, ?_, ?_, sym4_example⟩
  · intro G
    refine ⟨?_, toOrb3 G, fromOrb3 G, from_toOrb3 G, to_fromOrb3 G⟩
    intro r
    simp only [gPow_eq_pow]
    exact b3_properties G r
  · intro G
    refine ⟨?_, toOrb4 G, fromOrb4 G, from_toOrb4 G, to_fromOrb4 G⟩
    intro r
    simp only [gPow_eq_pow]
    obtain ⟨hΔx, hΔy, hΔz, hfullx, hfully, hfullz⟩ := b4_twist_comm G r
    exact ⟨hΔx, hΔy, hΔz, hfullx, hfully, hfullz, b4_twist_powers G r⟩
