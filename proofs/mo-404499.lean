import OMAStatements.S_mo_404499

namespace OMA.P_mo_404499

open OMA.S_mo_404499

/-! ### Part 1: Coxeter spherical finiteness classification -/

private theorem coxeter_ineq_iff (n p : Nat) (hn : 3 ≤ n) (hp : 2 ≤ p) :
    n * p < 2 * (n + p) ↔ (n - 2) * (p - 2) < 4 := by
  let a := n - 2
  let b := p - 2
  have hna : n = a + 2 := (Nat.sub_add_cancel (Nat.le_trans (by decide : 2 ≤ 3) hn)).symm
  have hpb : p = b + 2 := (Nat.sub_add_cancel hp).symm
  have hprod : n * p = a * b + 2 * a + 2 * b + 4 := by
    rw [hna, hpb, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm a 2]
    omega
  have hsum : 2 * (n + p) = 2 * a + 2 * b + 8 := by
    rw [hna, hpb]
    have h1 : a + 2 + (b + 2) = a + b + 4 := by omega
    rw [h1, Nat.mul_add, Nat.mul_add]
  rw [hprod, hsum]
  have hL : a * b + 2 * a + 2 * b + 4 = (a * b + 4) + (2 * a + 2 * b) := by
    rw [Nat.add_assoc (a * b) (2 * a) (2 * b), Nat.add_assoc (a * b),
      Nat.add_comm (2 * a + 2 * b) 4, ← Nat.add_assoc (a * b) 4]
  have hR : 2 * a + 2 * b + 8 = 8 + (2 * a + 2 * b) := Nat.add_comm _ 8
  rw [hL, hR]
  constructor
  · intro h
    have h1 : a * b + 4 < 4 + 4 := Nat.lt_of_add_lt_add_right h
    exact Nat.lt_of_add_lt_add_right h1
  · intro h
    have h1 : a * b + 4 < 4 + 4 := Nat.add_lt_add_right h 4
    exact Nat.add_lt_add_right h1 (2 * a + 2 * b)

theorem part1_coxeter_classification (n p : Nat) (hn : 3 ≤ n) (hp : 2 ≤ p) :
    (n * p < 2 * (n + p) ↔ (n - 2) * (p - 2) < 4) ∧
    (n = 3 → (n * p < 2 * (n + p) ↔ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5)) ∧
    (n = 4 → (n * p < 2 * (n + p) ↔ p = 2 ∨ p = 3)) ∧
    (n = 5 → (n * p < 2 * (n + p) ↔ p = 2 ∨ p = 3)) ∧
    (6 ≤ n → (n * p < 2 * (n + p) ↔ p = 2)) := by
  have hiff := coxeter_ineq_iff n p hn hp
  refine ⟨hiff, ?_, ?_, ?_, ?_⟩
  · intro hn3
    rw [hiff, hn3]
    change 1 * (p - 2) < 4 ↔ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5
    rw [Nat.one_mul]
    have hpb : p = (p - 2) + 2 := (Nat.sub_add_cancel hp).symm
    constructor
    · intro hlt
      cases hb : p - 2 with
      | zero => left; rw [hpb, hb]
      | succ k1 =>
        cases k1 with
        | zero => right; left; rw [hpb, hb]
        | succ k2 =>
          cases k2 with
          | zero => right; right; left; rw [hpb, hb]
          | succ k3 =>
            cases k3 with
            | zero => right; right; right; rw [hpb, hb]
            | succ k4 =>
              rw [hb] at hlt
              exact absurd hlt (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k4))))))
    · intro h
      rcases h with rfl | rfl | rfl | rfl <;> decide
  · intro hn4
    rw [hiff, hn4]
    change 2 * (p - 2) < 4 ↔ p = 2 ∨ p = 3
    have hpb : p = (p - 2) + 2 := (Nat.sub_add_cancel hp).symm
    constructor
    · intro hlt
      cases hb : p - 2 with
      | zero => left; rw [hpb, hb]
      | succ k1 =>
        cases k1 with
        | zero => right; rw [hpb, hb]
        | succ k2 =>
          rw [hb] at hlt
          have hge : 4 ≤ 2 * (k2 + 2) := by
            rw [Nat.mul_add]
            exact Nat.le_add_left 4 (2 * k2)
          exact absurd hlt (Nat.not_lt.mpr hge)
    · intro h
      rcases h with rfl | rfl <;> decide
  · intro hn5
    rw [hiff, hn5]
    change 3 * (p - 2) < 4 ↔ p = 2 ∨ p = 3
    have hpb : p = (p - 2) + 2 := (Nat.sub_add_cancel hp).symm
    constructor
    · intro hlt
      cases hb : p - 2 with
      | zero => left; rw [hpb, hb]
      | succ k1 =>
        cases k1 with
        | zero => right; rw [hpb, hb]
        | succ k2 =>
          rw [hb] at hlt
          have hge : 4 ≤ 3 * (k2 + 2) := by
            rw [Nat.mul_add]
            exact Nat.le_trans (by decide : 4 ≤ 6) (Nat.le_add_left 6 (3 * k2))
          exact absurd hlt (Nat.not_lt.mpr hge)
    · intro h
      rcases h with rfl | rfl <;> decide
  · intro hn6
    rw [hiff]
    have hge4 : 4 ≤ n - 2 := Nat.sub_le_sub_right hn6 2
    have hpb : p = (p - 2) + 2 := (Nat.sub_add_cancel hp).symm
    constructor
    · intro hlt
      cases hb : p - 2 with
      | zero => rw [hpb, hb]
      | succ k =>
        rw [hb] at hlt
        have h1 : 4 ≤ (n - 2) * (k + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          exact Nat.le_trans hge4 (Nat.le_add_left (n - 2) ((n - 2) * k))
        exact absurd hlt (Nat.not_lt.mpr h1)
    · intro hp2
      rw [hp2]
      exact Nat.zero_lt_succ 3

/-! ### Elementary `GroupData` lemmas -/

private theorem g_mul_left_cancel (G : GroupData) {x y z : G.Carrier}
    (h : G.mul x y = G.mul x z) : y = z := by
  have h1 := congrArg (G.mul (G.inv x)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.mul_left_inv, G.one_mul, G.one_mul] at h1
  exact h1

private theorem g_mul_right_inv (G : GroupData) (x : G.Carrier) :
    G.mul x (G.inv x) = G.one := by
  apply g_mul_left_cancel G (x := G.inv x)
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul, G.mul_one]

private theorem g_mul_right_cancel (G : GroupData) {x y z : G.Carrier}
    (h : G.mul x z = G.mul y z) : x = y := by
  have h1 := congrArg (fun w => G.mul w (G.inv z)) h
  rw [G.mul_assoc, G.mul_assoc, g_mul_right_inv, G.mul_one, G.mul_one] at h1
  exact h1

private theorem g_inv_unique (G : GroupData) {x y : G.Carrier}
    (h : G.mul x y = G.one) : y = G.inv x := by
  apply g_mul_left_cancel G (x := x)
  rw [h, g_mul_right_inv]

private theorem g_inv_inv (G : GroupData) (x : G.Carrier) : G.inv (G.inv x) = x :=
  (g_inv_unique G (G.mul_left_inv x)).symm

private theorem g_inv_mul (G : GroupData) (x y : G.Carrier) :
    G.inv (G.mul x y) = G.mul (G.inv y) (G.inv x) := by
  symm
  apply g_inv_unique G
  rw [G.mul_assoc, ← G.mul_assoc y, g_mul_right_inv, G.one_mul, g_mul_right_inv]

private theorem g_pow2 (G : GroupData) (x : G.Carrier) :
    gPow G x 2 = G.mul x x := by
  change G.mul (G.mul G.one x) x = _
  rw [G.one_mul]

private theorem g_pow3 (G : GroupData) (x : G.Carrier) :
    gPow G x 3 = G.mul (G.mul x x) x := by
  change G.mul (gPow G x 2) x = _
  rw [g_pow2]

private theorem g_pow4 (G : GroupData) (x : G.Carrier) :
    gPow G x 4 = G.mul (G.mul (G.mul x x) x) x := by
  change G.mul (gPow G x 3) x = _
  rw [g_pow3]

/-! ### Part 2: `B_3` full-twist centrality and universal presentation of `B_3 / Z(B_3)` -/

private theorem b3_props (G : GroupData) (r : B3Rep G) :
    b3FullTwist r = gPow G (G.mul (G.mul r.s1 r.s2) r.s1) 2 ∧
    G.mul (b3FullTwist r) r.s1 = G.mul r.s1 (b3FullTwist r) ∧
    G.mul (b3FullTwist r) r.s2 = G.mul r.s2 (b3FullTwist r) := by
  let s1 := r.s1
  let s2 := r.s2
  have hb : G.mul (G.mul s1 s2) s1 = G.mul (G.mul s2 s1) s2 := r.braid12
  have h1 : b3FullTwist r = gPow G (G.mul (G.mul s1 s2) s1) 2 := by
    unfold b3FullTwist
    rw [g_pow3, g_pow2]
    calc G.mul (G.mul (G.mul s1 s2) (G.mul s1 s2)) (G.mul s1 s2)
        = G.mul (G.mul (G.mul (G.mul s1 s2) s1) s2) (G.mul s1 s2) := by rw [← G.mul_assoc (G.mul s1 s2) s1 s2]
      _ = G.mul (G.mul (G.mul s1 s2) s1) (G.mul s2 (G.mul s1 s2)) := by rw [G.mul_assoc]
      _ = G.mul (G.mul (G.mul s1 s2) s1) (G.mul (G.mul s2 s1) s2) := by rw [← G.mul_assoc s2 s1 s2]
      _ = G.mul (G.mul (G.mul s1 s2) s1) (G.mul (G.mul s1 s2) s1) := by rw [← hb]
  have hhalf_s1 : G.mul (G.mul (G.mul s1 s2) s1) s1 = G.mul s2 (G.mul (G.mul s1 s2) s1) := by
    calc G.mul (G.mul (G.mul s1 s2) s1) s1
        = G.mul (G.mul (G.mul s2 s1) s2) s1 := by rw [hb]
      _ = G.mul s2 (G.mul (G.mul s1 s2) s1) := by rw [G.mul_assoc s2 s1 s2, G.mul_assoc s2]
  have hhalf_s2 : G.mul (G.mul (G.mul s1 s2) s1) s2 = G.mul s1 (G.mul (G.mul s1 s2) s1) := by
    calc G.mul (G.mul (G.mul s1 s2) s1) s2
        = G.mul s1 (G.mul (G.mul s2 s1) s2) := by rw [G.mul_assoc s1 s2 s1, G.mul_assoc s1]
      _ = G.mul s1 (G.mul (G.mul s1 s2) s1) := by rw [← hb]
  refine ⟨h1, ?_, ?_⟩
  · rw [h1, g_pow2, G.mul_assoc, hhalf_s1, ← G.mul_assoc, hhalf_s2, G.mul_assoc]
  · rw [h1, g_pow2, G.mul_assoc, hhalf_s2, ← G.mul_assoc, hhalf_s1, G.mul_assoc]

private def b3ToOrb (G : GroupData) (r : B3CentralRep G) : Orb3Rep G where
  a := G.mul (G.mul r.s1 r.s2) r.s1
  b := G.mul r.s1 r.s2
  ha2 := by
    have h := (b3_props G r.toB3Rep).1
    rw [← h]
    exact r.twist_one
  hb3 := r.twist_one

private def orbToB3 (G : GroupData) (o : Orb3Rep G) : B3CentralRep G where
  s1 := G.mul (G.inv o.b) o.a
  s2 := G.mul o.a (G.inv o.b)
  braid12 := by
    have ha : G.mul o.a o.a = G.one := by rw [← g_pow2]; exact o.ha2
    have hb : G.mul (G.mul o.b o.b) o.b = G.one := by rw [← g_pow3]; exact o.hb3
    have ha_inv : G.inv o.a = o.a := (g_inv_unique G ha).symm
    have hbb_inv : G.mul o.b o.b = G.inv o.b := by
      have h1 : G.mul o.b (G.mul o.b o.b) = G.one := by rw [← G.mul_assoc]; exact hb
      exact g_inv_unique G h1
    have hbi_bi : G.mul (G.inv o.b) (G.inv o.b) = o.b := by
      apply g_mul_left_cancel G (x := o.b)
      rw [← G.mul_assoc, g_mul_right_inv, G.one_mul, ← hbb_inv]
    calc G.mul (G.mul (G.mul (G.inv o.b) o.a) (G.mul o.a (G.inv o.b))) (G.mul (G.inv o.b) o.a)
        = G.mul (G.mul (G.inv o.b) (G.mul (G.mul o.a o.a) (G.inv o.b))) (G.mul (G.inv o.b) o.a) := by
          rw [G.mul_assoc (G.inv o.b) o.a, ← G.mul_assoc o.a o.a]
      _ = G.mul (G.mul (G.inv o.b) (G.inv o.b)) (G.mul (G.inv o.b) o.a) := by
          rw [ha, G.one_mul]
      _ = G.mul o.b (G.mul (G.inv o.b) o.a) := by rw [hbi_bi]
      _ = o.a := by rw [← G.mul_assoc, g_mul_right_inv, G.one_mul]
      _ = G.mul o.a (G.mul (G.inv o.b) o.b) := by rw [G.mul_left_inv, G.mul_one]
      _ = G.mul (G.mul o.a (G.inv o.b)) (G.mul (G.inv o.b) (G.inv o.b)) := by
          rw [hbi_bi, G.mul_assoc]
      _ = G.mul (G.mul o.a (G.inv o.b)) (G.mul (G.inv o.b) (G.mul (G.mul o.a o.a) (G.inv o.b))) := by
          rw [ha, G.one_mul]
      _ = G.mul (G.mul (G.mul o.a (G.inv o.b)) (G.mul (G.inv o.b) o.a)) (G.mul o.a (G.inv o.b)) := by
          rw [G.mul_assoc o.a o.a (G.inv o.b),
            ← G.mul_assoc (G.inv o.b) o.a (G.mul o.a (G.inv o.b)),
            ← G.mul_assoc (G.mul o.a (G.inv o.b)) (G.mul (G.inv o.b) o.a)]
  twist_one := by
    have ha : G.mul o.a o.a = G.one := by rw [← g_pow2]; exact o.ha2
    have hbi_bi : G.mul (G.inv o.b) (G.inv o.b) = o.b := by
      have hb : G.mul (G.mul o.b o.b) o.b = G.one := by rw [← g_pow3]; exact o.hb3
      have hbb_inv : G.mul o.b o.b = G.inv o.b := by
        apply g_inv_unique G
        rw [← G.mul_assoc]; exact hb
      apply g_mul_left_cancel G (x := o.b)
      rw [← G.mul_assoc, g_mul_right_inv, G.one_mul, ← hbb_inv]
    have hs1s2 : G.mul (G.mul (G.inv o.b) o.a) (G.mul o.a (G.inv o.b)) = o.b := by
      rw [G.mul_assoc (G.inv o.b) o.a, ← G.mul_assoc o.a o.a, ha, G.one_mul, hbi_bi]
    rw [hs1s2]
    exact o.hb3

theorem part2_b3_central (G : GroupData) :
    (∀ r : B3Rep G,
      b3FullTwist r = gPow G (G.mul (G.mul r.s1 r.s2) r.s1) 2 ∧
      G.mul (b3FullTwist r) r.s1 = G.mul r.s1 (b3FullTwist r) ∧
      G.mul (b3FullTwist r) r.s2 = G.mul r.s2 (b3FullTwist r)) ∧
    (∃ (toOrb : B3CentralRep G → Orb3Rep G) (ofOrb : Orb3Rep G → B3CentralRep G),
      (∀ r : B3CentralRep G, ofOrb (toOrb r) = r) ∧
      (∀ o : Orb3Rep G, toOrb (ofOrb o) = o)) := by
  refine ⟨b3_props G, b3ToOrb G, orbToB3 G, ?_, ?_⟩
  · intro r
    cases r with
    | mk toB3 htw =>
      cases toB3 with
      | mk s1 s2 hbr =>
        unfold orbToB3 b3ToOrb
        dsimp only
        have hs1 : G.mul (G.inv (G.mul s1 s2)) (G.mul (G.mul s1 s2) s1) = s1 := by
          rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]
        have hs2 : G.mul (G.mul (G.mul s1 s2) s1) (G.inv (G.mul s1 s2)) = s2 := by
          rw [hbr, g_inv_mul, G.mul_assoc (G.mul s2 s1), ← G.mul_assoc s2 (G.inv s2),
            g_mul_right_inv, G.one_mul, G.mul_assoc, g_mul_right_inv, G.mul_one]
        congr 1
        congr 1
  · intro o
    cases o with
    | mk a b ha2 hb3 =>
      unfold b3ToOrb orbToB3
      dsimp only
      have ha : G.mul a a = G.one := by rw [← g_pow2]; exact ha2
      have hbi_bi : G.mul (G.inv b) (G.inv b) = b := by
        have hb : G.mul (G.mul b b) b = G.one := by rw [← g_pow3]; exact hb3
        have hbb_inv : G.mul b b = G.inv b := by
          apply g_inv_unique G; rw [← G.mul_assoc]; exact hb
        apply g_mul_left_cancel G (x := b)
        rw [← G.mul_assoc, g_mul_right_inv, G.one_mul, ← hbb_inv]
      have hs1s2 : G.mul (G.mul (G.inv b) a) (G.mul a (G.inv b)) = b := by
        rw [G.mul_assoc (G.inv b) a, ← G.mul_assoc a a, ha, G.one_mul, hbi_bi]
      have ha' : G.mul (G.mul (G.mul (G.inv b) a) (G.mul a (G.inv b))) (G.mul (G.inv b) a) = a := by
        rw [hs1s2, ← G.mul_assoc, g_mul_right_inv, G.one_mul]
      congr 1

/-! ### Part 3: `B_4` full-twist centrality and universal presentation of `B_4 / Z(B_4)` -/

private theorem b4_props (G : GroupData) (r : B4Rep G) :
    let Δ := b4HalfTwist r
    let a := G.mul (G.mul r.s1 r.s2) r.s3
    let b := G.mul a r.s1
    G.mul Δ r.s1 = G.mul r.s3 Δ ∧
    G.mul Δ r.s2 = G.mul r.s2 Δ ∧
    G.mul Δ r.s3 = G.mul r.s1 Δ ∧
    G.mul (b4FullTwist r) r.s1 = G.mul r.s1 (b4FullTwist r) ∧
    G.mul (b4FullTwist r) r.s2 = G.mul r.s2 (b4FullTwist r) ∧
    G.mul (b4FullTwist r) r.s3 = G.mul r.s3 (b4FullTwist r) ∧
    gPow G a 4 = b4FullTwist r ∧
    gPow G b 3 = b4FullTwist r ∧
    G.mul (gPow G a 2) (G.mul (G.mul b a) b) =
      G.mul (G.mul (G.mul b a) b) (gPow G a 2) := by
  let s1 := r.s1
  let s2 := r.s2
  let s3 := r.s3
  let a := G.mul (G.mul s1 s2) s3
  let b := G.mul a s1
  let Δ := b4HalfTwist r
  have h12 : G.mul (G.mul s1 s2) s1 = G.mul (G.mul s2 s1) s2 := r.braid12
  have h23 : G.mul (G.mul s2 s3) s2 = G.mul (G.mul s3 s2) s3 := r.braid23
  have h13 : G.mul s1 s3 = G.mul s3 s1 := r.comm13
  have ha_s1 : G.mul a s1 = G.mul s2 a := by
    calc G.mul (G.mul (G.mul s1 s2) s3) s1
        = G.mul (G.mul s1 s2) (G.mul s3 s1) := by rw [G.mul_assoc]
      _ = G.mul (G.mul s1 s2) (G.mul s1 s3) := by rw [h13]
      _ = G.mul (G.mul (G.mul s1 s2) s1) s3 := by rw [← G.mul_assoc]
      _ = G.mul (G.mul (G.mul s2 s1) s2) s3 := by rw [h12]
      _ = G.mul s2 (G.mul (G.mul s1 s2) s3) := by rw [G.mul_assoc s2 s1 s2, G.mul_assoc s2]
  have ha_s2 : G.mul a s2 = G.mul s3 a := by
    calc G.mul (G.mul (G.mul s1 s2) s3) s2
        = G.mul s1 (G.mul (G.mul s2 s3) s2) := by rw [G.mul_assoc s1 s2 s3, G.mul_assoc s1]
      _ = G.mul s1 (G.mul (G.mul s3 s2) s3) := by rw [h23]
      _ = G.mul (G.mul (G.mul s1 s3) s2) s3 := by rw [← G.mul_assoc s1 (G.mul s3 s2) s3, ← G.mul_assoc s1 s3 s2]
      _ = G.mul (G.mul (G.mul s3 s1) s2) s3 := by rw [h13]
      _ = G.mul s3 (G.mul (G.mul s1 s2) s3) := by rw [G.mul_assoc s3 s1 s2, G.mul_assoc s3]
  have hΔ_def : Δ = G.mul (G.mul (G.mul a s1) s2) s1 := rfl
  have hΔ_s1 : G.mul Δ s1 = G.mul s3 Δ := by
    calc G.mul (G.mul (G.mul (G.mul a s1) s2) s1) s1
        = G.mul (G.mul a (G.mul (G.mul s1 s2) s1)) s1 := by
          rw [G.mul_assoc a s1 s2, G.mul_assoc a (G.mul s1 s2) s1]
      _ = G.mul (G.mul a (G.mul (G.mul s2 s1) s2)) s1 := by rw [h12]
      _ = G.mul (G.mul (G.mul (G.mul a s2) s1) s2) s1 := by
          rw [← G.mul_assoc a (G.mul s2 s1) s2, ← G.mul_assoc a s2 s1]
      _ = G.mul (G.mul (G.mul (G.mul s3 a) s1) s2) s1 := by rw [ha_s2]
      _ = G.mul s3 (G.mul (G.mul (G.mul a s1) s2) s1) := by
          rw [G.mul_assoc s3 a s1, G.mul_assoc s3 (G.mul a s1) s2, G.mul_assoc s3]
  have hΔ_s2 : G.mul Δ s2 = G.mul s2 Δ := by
    calc G.mul (G.mul (G.mul (G.mul a s1) s2) s1) s2
        = G.mul (G.mul a s1) (G.mul (G.mul s2 s1) s2) := by
          rw [G.mul_assoc (G.mul a s1) s2 s1, G.mul_assoc (G.mul a s1)]
      _ = G.mul (G.mul a s1) (G.mul (G.mul s1 s2) s1) := by rw [← h12]
      _ = G.mul (G.mul (G.mul (G.mul a s1) s1) s2) s1 := by
          rw [← G.mul_assoc (G.mul a s1) (G.mul s1 s2) s1, ← G.mul_assoc (G.mul a s1) s1 s2]
      _ = G.mul (G.mul (G.mul (G.mul s2 a) s1) s2) s1 := by rw [ha_s1]
      _ = G.mul s2 (G.mul (G.mul (G.mul a s1) s2) s1) := by
          rw [G.mul_assoc s2 a s1, G.mul_assoc s2 (G.mul a s1) s2, G.mul_assoc s2]
  have hΔ_s3 : G.mul Δ s3 = G.mul s1 Δ := by
    calc G.mul (G.mul (G.mul (G.mul a s1) s2) s1) s3
        = G.mul (G.mul (G.mul a s1) s2) (G.mul s1 s3) := by rw [G.mul_assoc]
      _ = G.mul (G.mul (G.mul a s1) s2) (G.mul s3 s1) := by rw [h13]
      _ = G.mul (G.mul (G.mul (G.mul a s1) s2) s3) s1 := by rw [← G.mul_assoc]
      _ = G.mul (G.mul (G.mul (G.mul s1 s2) (G.mul (G.mul s3 s1) s2)) s3) s1 := by
          rw [G.mul_assoc (G.mul s1 s2) s3 s1, G.mul_assoc (G.mul s1 s2)]
      _ = G.mul (G.mul (G.mul (G.mul s1 s2) (G.mul (G.mul s1 s3) s2)) s3) s1 := by rw [h13]
      _ = G.mul (G.mul (G.mul (G.mul s1 s2) s1) (G.mul (G.mul s3 s2) s3)) s1 := by
          rw [G.mul_assoc s1 s3 s2, ← G.mul_assoc (G.mul s1 s2) s1 (G.mul s3 s2),
            G.mul_assoc (G.mul (G.mul s1 s2) s1) (G.mul s3 s2) s3]
      _ = G.mul (G.mul (G.mul (G.mul s2 s1) s2) (G.mul (G.mul s2 s3) s2)) s1 := by
          rw [h12, ← h23]
      _ = G.mul (G.mul (G.mul (G.mul s1 s2) s1) (G.mul (G.mul s2 s3) s2)) s1 := by rw [← h12]
      _ = G.mul (G.mul s1 (G.mul (G.mul (G.mul s2 s1) s2) (G.mul s3 s2))) s1 := by
          rw [G.mul_assoc s1 s2 s1, G.mul_assoc s1 (G.mul s2 s1),
            G.mul_assoc s2 s3 s2, ← G.mul_assoc (G.mul s2 s1) s2 (G.mul s3 s2)]
      _ = G.mul (G.mul s1 (G.mul (G.mul (G.mul s1 s2) s1) (G.mul s3 s2))) s1 := by rw [← h12]
      _ = G.mul (G.mul s1 (G.mul (G.mul (G.mul s1 s2) (G.mul s1 s3)) s2)) s1 := by
          rw [← G.mul_assoc (G.mul (G.mul s1 s2) s1) s3 s2, G.mul_assoc (G.mul s1 s2) s1 s3]
      _ = G.mul (G.mul s1 (G.mul (G.mul (G.mul s1 s2) (G.mul s3 s1)) s2)) s1 := by rw [h13]
      _ = G.mul s1 (G.mul (G.mul (G.mul a s1) s2) s1) := by
          rw [← G.mul_assoc (G.mul s1 s2) s3 s1, G.mul_assoc s1]
  have hD2_s1 : G.mul (b4FullTwist r) s1 = G.mul s1 (b4FullTwist r) := by
    unfold b4FullTwist
    rw [G.mul_assoc, hΔ_s1, ← G.mul_assoc, hΔ_s3, G.mul_assoc]
  have hD2_s2 : G.mul (b4FullTwist r) s2 = G.mul s2 (b4FullTwist r) := by
    unfold b4FullTwist
    rw [G.mul_assoc, hΔ_s2, ← G.mul_assoc, hΔ_s2, G.mul_assoc]
  have hD2_s3 : G.mul (b4FullTwist r) s3 = G.mul s3 (b4FullTwist r) := by
    unfold b4FullTwist
    rw [G.mul_assoc, hΔ_s3, ← G.mul_assoc, hΔ_s1, G.mul_assoc]
  have hb3_eq_a4 : gPow G b 3 = gPow G a 4 := by
    rw [g_pow3, g_pow4]
    calc G.mul (G.mul (G.mul a s1) (G.mul a s1)) (G.mul a s1)
        = G.mul (G.mul (G.mul a s1) (G.mul s2 a)) (G.mul s2 a) := by rw [ha_s1]
      _ = G.mul (G.mul (G.mul (G.mul a s1) s2) a) (G.mul s2 a) := by
          rw [← G.mul_assoc (G.mul a s1) s2 a]
      _ = G.mul (G.mul (G.mul a s1) s2) (G.mul (G.mul a s2) a) := by
          rw [G.mul_assoc, ← G.mul_assoc a s2 a]
      _ = G.mul (G.mul (G.mul a s1) s2) (G.mul (G.mul s3 a) a) := by rw [ha_s2]
      _ = G.mul (G.mul (G.mul (G.mul (G.mul a s1) s2) s3) a) a := by
          rw [← G.mul_assoc (G.mul (G.mul a s1) s2) (G.mul s3 a) a,
            ← G.mul_assoc (G.mul (G.mul a s1) s2) s3 a]
      _ = G.mul (G.mul (G.mul a a) a) a := by
          rw [G.mul_assoc a s1 s2, G.mul_assoc a (G.mul s1 s2) s3]
  have hΔ_right : Δ = G.mul (G.mul s2 s3) b := by
    calc Δ = G.mul (G.mul (G.mul (G.mul s1 s2) s3) (G.mul s1 s2)) s1 := by
            rw [hΔ_def, G.mul_assoc a s1 s2]
      _ = G.mul (G.mul (G.mul s1 s2) (G.mul (G.mul s3 s1) s2)) s1 := by
            rw [G.mul_assoc (G.mul s1 s2) s3 (G.mul s1 s2), ← G.mul_assoc s3 s1 s2]
      _ = G.mul (G.mul (G.mul s1 s2) (G.mul (G.mul s1 s3) s2)) s1 := by rw [h13]
      _ = G.mul (G.mul (G.mul (G.mul s1 s2) s1) (G.mul s3 s2)) s1 := by
            rw [G.mul_assoc s1 s3 s2, ← G.mul_assoc (G.mul s1 s2) s1 (G.mul s3 s2)]
      _ = G.mul (G.mul (G.mul (G.mul s2 s1) s2) (G.mul s3 s2)) s1 := by rw [h12]
      _ = G.mul (G.mul (G.mul s2 s1) (G.mul (G.mul s2 s3) s2)) s1 := by
            rw [G.mul_assoc (G.mul s2 s1) s2 (G.mul s3 s2), ← G.mul_assoc s2 s3 s2]
      _ = G.mul (G.mul (G.mul s2 s1) (G.mul (G.mul s3 s2) s3)) s1 := by rw [h23]
      _ = G.mul (G.mul (G.mul (G.mul s2 (G.mul s1 s3)) s2) s3) s1 := by
            rw [← G.mul_assoc (G.mul s2 s1) (G.mul s3 s2) s3,
              ← G.mul_assoc (G.mul s2 s1) s3 s2, G.mul_assoc s2 s1 s3]
      _ = G.mul (G.mul (G.mul (G.mul s2 (G.mul s3 s1)) s2) s3) s1 := by rw [h13]
      _ = G.mul (G.mul s2 s3) b := by
            rw [← G.mul_assoc s2 s3 s1, G.mul_assoc (G.mul s2 s3) s1 s2,
              G.mul_assoc (G.mul s2 s3) (G.mul s1 s2) s3,
              G.mul_assoc (G.mul s2 s3) a s1]
  have hb3_eq_D2 : gPow G b 3 = b4FullTwist r := by
    unfold b4FullTwist
    rw [g_pow3]
    calc G.mul (G.mul b b) b
        = G.mul (G.mul b (G.mul (G.mul (G.mul s1 s2) s3) s1)) b := rfl
      _ = G.mul (G.mul b (G.mul (G.mul s1 s2) (G.mul s3 s1))) b := by
          rw [G.mul_assoc (G.mul s1 s2) s3 s1]
      _ = G.mul (G.mul b (G.mul (G.mul s1 s2) (G.mul s1 s3))) b := by rw [h13]
      _ = G.mul (G.mul b (G.mul (G.mul (G.mul s1 s2) s1) s3)) b := by
          rw [← G.mul_assoc (G.mul s1 s2) s1 s3]
      _ = G.mul (G.mul b (G.mul (G.mul (G.mul s2 s1) s2) s3)) b := by rw [h12]
      _ = G.mul (G.mul (G.mul b s2) s1) (G.mul (G.mul s2 s3) b) := by
          rw [G.mul_assoc (G.mul s2 s1) s2 s3,
            ← G.mul_assoc b (G.mul s2 s1) (G.mul s2 s3),
            ← G.mul_assoc b s2 s1,
            G.mul_assoc (G.mul (G.mul b s2) s1) (G.mul s2 s3) b]
      _ = G.mul Δ Δ := by rw [← hΔ_right]; rfl
  have ha4_eq_D2 : gPow G a 4 = b4FullTwist r := hb3_eq_a4.symm.trans hb3_eq_D2
  have ha2_s1 : G.mul (gPow G a 2) s1 = G.mul s3 (gPow G a 2) := by
    rw [g_pow2, G.mul_assoc, ha_s1, ← G.mul_assoc, ha_s2, G.mul_assoc]
  have ha2_s3 : G.mul (gPow G a 2) s3 = G.mul s1 (gPow G a 2) := by
    have ha2a2 : G.mul (gPow G a 2) (gPow G a 2) = gPow G a 4 := by
      rw [g_pow2, g_pow4, ← G.mul_assoc (G.mul a a) a a]
    apply g_mul_right_cancel G (z := gPow G a 2)
    calc G.mul (G.mul (gPow G a 2) s3) (gPow G a 2)
        = G.mul (gPow G a 2) (G.mul s3 (gPow G a 2)) := G.mul_assoc _ _ _
      _ = G.mul (gPow G a 2) (G.mul (gPow G a 2) s1) := by rw [← ha2_s1]
      _ = G.mul (G.mul (gPow G a 2) (gPow G a 2)) s1 := (G.mul_assoc _ _ _).symm
      _ = G.mul (b4FullTwist r) s1 := by rw [ha2a2, ha4_eq_D2]
      _ = G.mul s1 (b4FullTwist r) := hD2_s1
      _ = G.mul s1 (G.mul (gPow G a 2) (gPow G a 2)) := by rw [← ha4_eq_D2, ← ha2a2]
      _ = G.mul (G.mul s1 (gPow G a 2)) (gPow G a 2) := (G.mul_assoc _ _ _).symm
  have hbab : G.mul (G.mul b a) b = G.mul (G.mul a (G.mul s3 s1)) (gPow G a 2) := by
    calc G.mul (G.mul (G.mul a s1) a) (G.mul a s1)
        = G.mul (G.mul a s1) (G.mul (gPow G a 2) s1) := by
          rw [g_pow2, G.mul_assoc (G.mul a s1) a (G.mul a s1), ← G.mul_assoc a a s1]
      _ = G.mul (G.mul a s1) (G.mul s3 (gPow G a 2)) := by rw [ha2_s1]
      _ = G.mul (G.mul a (G.mul s1 s3)) (gPow G a 2) := by
          rw [← G.mul_assoc (G.mul a s1) s3, G.mul_assoc a s1 s3]
      _ = G.mul (G.mul a (G.mul s3 s1)) (gPow G a 2) := by rw [h13]
  have hcomm_bab :
      G.mul (gPow G a 2) (G.mul (G.mul b a) b) =
        G.mul (G.mul (G.mul b a) b) (gPow G a 2) := by
    have ha2_s3s1 : G.mul (gPow G a 2) (G.mul s3 s1) = G.mul (G.mul s3 s1) (gPow G a 2) := by
      rw [← G.mul_assoc, ha2_s3, G.mul_assoc, ha2_s1, ← G.mul_assoc, h13]
    have ha2_a : G.mul (gPow G a 2) a = G.mul a (gPow G a 2) := by
      rw [g_pow2, G.mul_assoc]
    rw [hbab, ← G.mul_assoc, ← G.mul_assoc, ha2_a, G.mul_assoc a (gPow G a 2) (G.mul s3 s1),
      ha2_s3s1, ← G.mul_assoc a (G.mul s3 s1) (gPow G a 2), G.mul_assoc]
  exact ⟨hΔ_s1, hΔ_s2, hΔ_s3, hD2_s1, hD2_s2, hD2_s3, ha4_eq_D2, hb3_eq_D2, hcomm_bab⟩

private def b4ToOrb (G : GroupData) (r : B4CentralRep G) : Orb4Rep G where
  a := G.mul (G.mul r.s1 r.s2) r.s3
  b := G.mul (G.mul (G.mul r.s1 r.s2) r.s3) r.s1
  ha4 := by
    have h := (b4_props G r.toB4Rep).2.2.2.2.2.2.1
    rw [h]
    exact r.twist_one
  hb3 := by
    have h := (b4_props G r.toB4Rep).2.2.2.2.2.2.2.1
    rw [h]
    exact r.twist_one
  hcomm := (b4_props G r.toB4Rep).2.2.2.2.2.2.2.2

private def orbToB4 (G : GroupData) (o : Orb4Rep G) : B4CentralRep G := by
  let a := o.a
  let b := o.b
  let a2 := gPow G a 2
  have ha2_def : a2 = G.mul a a := g_pow2 G a
  have ha4 : G.mul a2 a2 = G.one := by
    have h := o.ha4
    rw [g_pow4] at h
    rw [ha2_def, ← G.mul_assoc]
    exact h
  have ha2_inv : G.inv a2 = a2 := (g_inv_unique G ha4).symm
  have ha_inv_sq : G.mul (G.inv a) (G.inv a) = a2 := by
    rw [← g_inv_mul, ← ha2_def, ha2_inv]
  have ha_inv3 : G.mul a2 (G.inv a) = a := by
    apply g_mul_right_cancel G (z := a)
    rw [G.mul_assoc, G.mul_left_inv, G.mul_one, ha2_def]
  have ha_inv_a2 : G.mul (G.inv a) a2 = a := by
    rw [ha2_def, ← G.mul_assoc, G.mul_left_inv, G.one_mul]
  have hb3 : G.mul (G.mul b b) b = G.one := by rw [← g_pow3]; exact o.hb3
  have hbb_inv : G.mul b b = G.inv b := by
    apply g_inv_unique G
    rw [← G.mul_assoc]; exact hb3
  let s1 := G.mul (G.inv a) b
  let s2 := G.mul b (G.inv a)
  let s3 := G.mul (G.mul a b) a2
  have ha_s1 : G.mul a s1 = G.mul s2 a := by
    change G.mul a (G.mul (G.inv a) b) = G.mul (G.mul b (G.inv a)) a
    rw [← G.mul_assoc, g_mul_right_inv, G.one_mul, G.mul_assoc, G.mul_left_inv, G.mul_one]
  have ha_s2 : G.mul a s2 = G.mul s3 a := by
    change G.mul a (G.mul b (G.inv a)) = G.mul (G.mul (G.mul a b) a2) a
    have ha3 : G.mul a2 a = G.inv a := by
      apply g_inv_unique G
      rw [ha2_def, ← G.mul_assoc a (G.mul a a) a, ← G.mul_assoc a a a, ← g_pow4]
      exact o.ha4
    rw [G.mul_assoc (G.mul a b) a2 a, ha3, G.mul_assoc]
  have hs1s3 : G.mul s1 s3 = G.mul s3 s1 := by
    have hcomm := o.hcomm
    change G.mul (G.mul (G.inv a) b) (G.mul (G.mul a b) a2) =
      G.mul (G.mul (G.mul a b) a2) (G.mul (G.inv a) b)
    calc G.mul (G.mul (G.inv a) b) (G.mul (G.mul a b) a2)
        = G.mul (G.inv a) (G.mul (G.mul (G.mul b a) b) a2) := by
          rw [G.mul_assoc (G.inv a) b, ← G.mul_assoc b (G.mul a b) a2, ← G.mul_assoc b a b]
      _ = G.mul (G.inv a) (G.mul a2 (G.mul (G.mul b a) b)) := by rw [← hcomm]
      _ = G.mul a (G.mul (G.mul b a) b) := by rw [← G.mul_assoc, ha_inv_a2]
      _ = G.mul (G.mul (G.mul a b) a) b := by
          rw [← G.mul_assoc a (G.mul b a) b, ← G.mul_assoc a b a]
      _ = G.mul (G.mul (G.mul a b) (G.mul a2 (G.inv a))) b := by rw [ha_inv3]
      _ = G.mul (G.mul (G.mul a b) a2) (G.mul (G.inv a) b) := by
          rw [← G.mul_assoc (G.mul a b) a2 (G.inv a), G.mul_assoc]
  have hbraid12 : G.mul (G.mul s1 s2) s1 = G.mul (G.mul s2 s1) s2 := by
    have hcomm : G.mul a2 (G.mul (G.mul b a) b) = G.mul (G.mul (G.mul b a) b) a2 := o.hcomm
    have h1 : G.mul (G.inv b) (G.mul a2 (G.mul b a)) = G.mul (G.mul a b) (G.mul a2 (G.inv b)) := by
      have h0 := congrArg (fun x => G.mul (G.inv b) (G.mul x (G.inv b))) hcomm
      rw [← G.mul_assoc a2 (G.mul b a) b, G.mul_assoc (G.mul a2 (G.mul b a)) b (G.inv b),
        g_mul_right_inv, G.mul_one] at h0
      rw [G.mul_assoc (G.mul (G.mul b a) b) a2 (G.inv b),
        ← G.mul_assoc (G.inv b) (G.mul (G.mul b a) b),
        G.mul_assoc b a b, ← G.mul_assoc (G.inv b) b (G.mul a b),
        G.mul_left_inv, G.one_mul] at h0
      exact h0
    have h2 : G.mul (G.inv a) (G.mul (G.inv b) (G.mul a2 b)) =
        G.mul b (G.mul a2 (G.mul (G.inv b) (G.inv a))) := by
      have h0 := congrArg (fun x => G.mul (G.inv a) (G.mul x (G.inv a))) h1
      rw [← G.mul_assoc a2 b a, ← G.mul_assoc (G.inv b) (G.mul a2 b) a,
        G.mul_assoc (G.mul (G.inv b) (G.mul a2 b)) a (G.inv a),
        g_mul_right_inv, G.mul_one] at h0
      rw [G.mul_assoc (G.mul a b) (G.mul a2 (G.inv b)) (G.inv a),
        ← G.mul_assoc (G.inv a) (G.mul a b), ← G.mul_assoc (G.inv a) a b,
        G.mul_left_inv, G.one_mul, G.mul_assoc a2 (G.inv b) (G.inv a)] at h0
      exact h0
    change G.mul (G.mul (G.mul (G.inv a) b) (G.mul b (G.inv a))) (G.mul (G.inv a) b) =
      G.mul (G.mul (G.mul b (G.inv a)) (G.mul (G.inv a) b)) (G.mul b (G.inv a))
    calc G.mul (G.mul (G.mul (G.inv a) b) (G.mul b (G.inv a))) (G.mul (G.inv a) b)
        = G.mul (G.inv a) (G.mul (G.mul b b) (G.mul (G.mul (G.inv a) (G.inv a)) b)) := by
          rw [G.mul_assoc (G.inv a) b, ← G.mul_assoc b b (G.inv a),
            G.mul_assoc (G.inv a) (G.mul (G.mul b b) (G.inv a)),
            G.mul_assoc (G.mul b b) (G.inv a), ← G.mul_assoc (G.inv a) (G.inv a) b]
      _ = G.mul (G.inv a) (G.mul (G.inv b) (G.mul a2 b)) := by rw [hbb_inv, ha_inv_sq]
      _ = G.mul b (G.mul a2 (G.mul (G.inv b) (G.inv a))) := h2
      _ = G.mul b (G.mul (G.mul (G.inv a) (G.inv a)) (G.mul (G.mul b b) (G.inv a))) := by
          rw [ha_inv_sq, hbb_inv]
      _ = G.mul (G.mul (G.mul b (G.inv a)) (G.mul (G.inv a) b)) (G.mul b (G.inv a)) := by
          rw [G.mul_assoc (G.inv a) (G.inv a),
            ← G.mul_assoc b (G.inv a),
            G.mul_assoc b b (G.inv a),
            ← G.mul_assoc (G.inv a) b (G.mul b (G.inv a)),
            ← G.mul_assoc (G.mul b (G.inv a)) (G.mul (G.inv a) b)]
  have hbraid23 : G.mul (G.mul s2 s3) s2 = G.mul (G.mul s3 s2) s3 := by
    apply g_mul_right_cancel G (z := a)
    have hL : G.mul (G.mul (G.mul s2 s3) s2) a = G.mul a (G.mul (G.mul s1 s2) s1) := by
      rw [G.mul_assoc (G.mul s2 s3) s2 a, ← ha_s1,
        ← G.mul_assoc (G.mul s2 s3) a s1, G.mul_assoc s2 s3 a, ← ha_s2,
        ← G.mul_assoc s2 a s2, ← ha_s1, G.mul_assoc a s1 s2, G.mul_assoc a (G.mul s1 s2) s1]
    have hR : G.mul (G.mul (G.mul s3 s2) s3) a = G.mul a (G.mul (G.mul s2 s1) s2) := by
      rw [G.mul_assoc (G.mul s3 s2) s3 a, ← ha_s2,
        ← G.mul_assoc (G.mul s3 s2) a s2, G.mul_assoc s3 s2 a, ← ha_s1,
        ← G.mul_assoc s3 a s1, ← ha_s2, G.mul_assoc a s2 s1, G.mul_assoc a (G.mul s2 s1) s2]
    rw [hL, hR, hbraid12]
  let rep : B4Rep G := ⟨s1, s2, s3, hbraid12, hbraid23, hs1s3⟩
  have hs123 : G.mul (G.mul s1 s2) s3 = a := by
    change G.mul (G.mul (G.mul (G.inv a) b) (G.mul b (G.inv a))) (G.mul (G.mul a b) a2) = a
    calc G.mul (G.mul (G.mul (G.inv a) b) (G.mul b (G.inv a))) (G.mul (G.mul a b) a2)
        = G.mul (G.inv a) (G.mul (G.mul (G.mul b b) b) a2) := by
          rw [G.mul_assoc (G.inv a) b, ← G.mul_assoc b b (G.inv a),
            G.mul_assoc (G.inv a) (G.mul (G.mul b b) (G.inv a)),
            G.mul_assoc (G.mul b b) (G.inv a) (G.mul (G.mul a b) a2),
            ← G.mul_assoc (G.inv a) (G.mul a b) a2, ← G.mul_assoc (G.inv a) a b,
            G.mul_left_inv, G.one_mul, ← G.mul_assoc (G.mul b b) b a2]
      _ = G.mul (G.inv a) a2 := by rw [hb3, G.one_mul]
      _ = a := ha_inv_a2
  exact
    { toB4Rep := rep
      twist_one := by
        have h := (b4_props G rep).2.2.2.2.2.2.1
        change b4FullTwist rep = G.one
        rw [← h]
        have hs : G.mul (G.mul rep.s1 rep.s2) rep.s3 = a := hs123
        rw [hs]
        exact o.ha4 }

theorem part3_b4_central (G : GroupData) :
    (∀ r : B4Rep G,
      let Δ := b4HalfTwist r
      let a := G.mul (G.mul r.s1 r.s2) r.s3
      let b := G.mul a r.s1
      G.mul Δ r.s1 = G.mul r.s3 Δ ∧
      G.mul Δ r.s2 = G.mul r.s2 Δ ∧
      G.mul Δ r.s3 = G.mul r.s1 Δ ∧
      G.mul (b4FullTwist r) r.s1 = G.mul r.s1 (b4FullTwist r) ∧
      G.mul (b4FullTwist r) r.s2 = G.mul r.s2 (b4FullTwist r) ∧
      G.mul (b4FullTwist r) r.s3 = G.mul r.s3 (b4FullTwist r) ∧
      gPow G a 4 = b4FullTwist r ∧
      gPow G b 3 = b4FullTwist r ∧
      G.mul (gPow G a 2) (G.mul (G.mul b a) b) =
        G.mul (G.mul (G.mul b a) b) (gPow G a 2)) ∧
    (∃ (toOrb : B4CentralRep G → Orb4Rep G) (ofOrb : Orb4Rep G → B4CentralRep G),
      (∀ r : B4CentralRep G, ofOrb (toOrb r) = r) ∧
      (∀ o : Orb4Rep G, toOrb (ofOrb o) = o)) := by
  refine ⟨b4_props G, b4ToOrb G, orbToB4 G, ?_, ?_⟩
  · intro r
    cases r with
    | mk toB4 htw =>
      cases toB4 with
      | mk s1 s2 s3 h12 h23 h13 =>
        let a := G.mul (G.mul s1 s2) s3
        let b := G.mul a s1
        have ha_s1 : G.mul a s1 = G.mul s2 a := by
          calc G.mul (G.mul (G.mul s1 s2) s3) s1
              = G.mul (G.mul s1 s2) (G.mul s3 s1) := by rw [G.mul_assoc]
            _ = G.mul (G.mul s1 s2) (G.mul s1 s3) := by rw [h13]
            _ = G.mul (G.mul (G.mul s1 s2) s1) s3 := by rw [← G.mul_assoc]
            _ = G.mul (G.mul (G.mul s2 s1) s2) s3 := by rw [h12]
            _ = G.mul s2 (G.mul (G.mul s1 s2) s3) := by rw [G.mul_assoc s2 s1 s2, G.mul_assoc s2]
        have ha_s2 : G.mul a s2 = G.mul s3 a := by
          calc G.mul (G.mul (G.mul s1 s2) s3) s2
              = G.mul s1 (G.mul (G.mul s2 s3) s2) := by rw [G.mul_assoc s1 s2 s3, G.mul_assoc s1]
            _ = G.mul s1 (G.mul (G.mul s3 s2) s3) := by rw [h23]
            _ = G.mul (G.mul (G.mul s1 s3) s2) s3 := by rw [← G.mul_assoc s1 (G.mul s3 s2) s3, ← G.mul_assoc s1 s3 s2]
            _ = G.mul (G.mul (G.mul s3 s1) s2) s3 := by rw [h13]
            _ = G.mul s3 (G.mul (G.mul s1 s2) s3) := by rw [G.mul_assoc s3 s1 s2, G.mul_assoc s3]
        have ha4 : gPow G a 4 = G.one := by
          have h := (b4_props G ⟨s1, s2, s3, h12, h23, h13⟩).2.2.2.2.2.2.1
          rw [h]; exact htw
        have hs1' : G.mul (G.inv a) b = s1 := by
          change G.mul (G.inv a) (G.mul a s1) = s1
          rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]
        have hs2' : G.mul b (G.inv a) = s2 := by
          change G.mul (G.mul a s1) (G.inv a) = s2
          rw [ha_s1, G.mul_assoc, g_mul_right_inv, G.mul_one]
        have hs3' : G.mul (G.mul a b) (gPow G a 2) = s3 := by
          have ha2_a : G.mul (gPow G a 2) a = G.inv a := by
            apply g_inv_unique G
            rw [g_pow2, ← G.mul_assoc a (G.mul a a) a, ← G.mul_assoc a a a]
            rw [g_pow4] at ha4
            exact ha4
          apply g_mul_right_cancel G (z := a)
          rw [G.mul_assoc (G.mul a b) (gPow G a 2) a, ha2_a,
            G.mul_assoc a b (G.inv a), hs2', ha_s2]
        unfold orbToB4 b4ToOrb
        dsimp only
        congr 1
        congr 1
  · intro o
    cases o with
    | mk a b ha4 hb3 hcomm =>
      unfold b4ToOrb orbToB4
      dsimp only
      have ha2_def : gPow G a 2 = G.mul a a := g_pow2 G a
      have ha_inv_a2 : G.mul (G.inv a) (gPow G a 2) = a := by
        rw [ha2_def, ← G.mul_assoc, G.mul_left_inv, G.one_mul]
      have hb3' : G.mul (G.mul b b) b = G.one := by rw [← g_pow3]; exact hb3
      have hs123 : G.mul (G.mul (G.mul (G.inv a) b) (G.mul b (G.inv a)))
          (G.mul (G.mul a b) (gPow G a 2)) = a := by
        calc G.mul (G.mul (G.mul (G.inv a) b) (G.mul b (G.inv a)))
              (G.mul (G.mul a b) (gPow G a 2))
            = G.mul (G.inv a) (G.mul (G.mul (G.mul b b) b) (gPow G a 2)) := by
              rw [G.mul_assoc (G.inv a) b, ← G.mul_assoc b b (G.inv a),
                G.mul_assoc (G.inv a) (G.mul (G.mul b b) (G.inv a)),
                G.mul_assoc (G.mul b b) (G.inv a) (G.mul (G.mul a b) (gPow G a 2)),
                ← G.mul_assoc (G.inv a) (G.mul a b) (gPow G a 2), ← G.mul_assoc (G.inv a) a b,
                G.mul_left_inv, G.one_mul, ← G.mul_assoc (G.mul b b) b (gPow G a 2)]
          _ = G.mul (G.inv a) (gPow G a 2) := by rw [hb3', G.one_mul]
          _ = a := ha_inv_a2
      have hb' : G.mul (G.mul (G.mul (G.mul (G.inv a) b) (G.mul b (G.inv a)))
          (G.mul (G.mul a b) (gPow G a 2))) (G.mul (G.inv a) b) = b := by
        rw [hs123, ← G.mul_assoc, g_mul_right_inv, G.one_mul]
      congr 1

/-! ### Part 4: Finite `p = 2` quotient witness in `S_4` -/

private def swap4 (i j : Fin 4) : Perm4 where
  toFun := fun x => if x = i then j else if x = j then i else x
  invFun := fun x => if x = i then j else if x = j then i else x
  left_inv := fun x => by
    cases x with
    | mk v hv =>
      cases i with
      | mk vi hvi =>
        cases j with
        | mk vj hvj =>
          refine Decidable.byCases (p := (⟨v, hv⟩ : Fin 4) = ⟨vi, hvi⟩) (fun h1 => ?_) (fun h1 => ?_)
          · rw [if_pos h1]
            refine Decidable.byCases (p := (⟨vj, hvj⟩ : Fin 4) = ⟨vi, hvi⟩) (fun h2 => ?_) (fun h2 => ?_)
            · rw [if_pos h2]; exact h2.trans h1.symm
            · rw [if_neg h2, if_pos rfl]; exact h1.symm
          · rw [if_neg h1]
            refine Decidable.byCases (p := (⟨v, hv⟩ : Fin 4) = ⟨vj, hvj⟩) (fun h2 => ?_) (fun h2 => ?_)
            · rw [if_pos h2, if_pos rfl]; exact h2.symm
            · rw [if_neg h2, if_neg h1, if_neg h2]
  right_inv := fun x => by
    cases x with
    | mk v hv =>
      cases i with
      | mk vi hvi =>
        cases j with
        | mk vj hvj =>
          refine Decidable.byCases (p := (⟨v, hv⟩ : Fin 4) = ⟨vi, hvi⟩) (fun h1 => ?_) (fun h1 => ?_)
          · rw [if_pos h1]
            refine Decidable.byCases (p := (⟨vj, hvj⟩ : Fin 4) = ⟨vi, hvi⟩) (fun h2 => ?_) (fun h2 => ?_)
            · rw [if_pos h2]; exact h2.trans h1.symm
            · rw [if_neg h2, if_pos rfl]; exact h1.symm
          · rw [if_neg h1]
            refine Decidable.byCases (p := (⟨v, hv⟩ : Fin 4) = ⟨vj, hvj⟩) (fun h2 => ?_) (fun h2 => ?_)
            · rw [if_pos h2, if_pos rfl]; exact h2.symm
            · rw [if_neg h2, if_neg h1, if_neg h2]

private theorem perm4_ext {p q : Perm4} (h : ∀ x : Fin 4, p.toFun x = q.toFun x) : p = q := by
  cases p with
  | mk f fi hfl hfr =>
    cases q with
    | mk g gi hgl hgr =>
      have hfg : f = g := funext h
      subst hfg
      have higi : fi = gi := by
        funext y
        have h1 := hgl (fi y)
        rw [hfr y] at h1
        exact h1.symm
      subst higi
      rfl

private theorem fin4_forall (P : Fin 4 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ x : Fin 4, P x := by
  intro x
  rcases x with ⟨v, hv⟩
  cases v with
  | zero => exact h0
  | succ v1 =>
    cases v1 with
    | zero => exact h1
    | succ v2 =>
      cases v2 with
      | zero => exact h2
      | succ v3 =>
        cases v3 with
        | zero => exact h3
        | succ v4 =>
          exact absurd hv (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le v4))))))

private def cyc4 : Perm4 where
  toFun := fun x =>
    match x with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 3
    | ⟨3, _⟩ => 0
  invFun := fun x =>
    match x with
    | ⟨0, _⟩ => 3
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 2
  left_inv := fin4_forall _ rfl rfl rfl rfl
  right_inv := fin4_forall _ rfl rfl rfl rfl

theorem part4_s4_witness :
    ∃ r : B4CentralRep sym4Group,
      gPow sym4Group r.s1 2 = sym4Group.one ∧
      r.s1 ≠ sym4Group.one ∧
      gPow sym4Group (sym4Group.mul (sym4Group.mul r.s1 r.s2) r.s3) 2 ≠ sym4Group.one := by
  let s1 := swap4 0 1
  let s2 := swap4 1 2
  let s3 := swap4 2 3
  let rep : B4Rep sym4Group :=
    { s1 := s1
      s2 := s2
      s3 := s3
      braid12 := perm4_ext (fin4_forall _ rfl rfl rfl rfl)
      braid23 := perm4_ext (fin4_forall _ rfl rfl rfl rfl)
      comm13 := perm4_ext (fin4_forall _ rfl rfl rfl rfl) }
  have ha_eq : sym4Group.mul (sym4Group.mul rep.s1 rep.s2) rep.s3 = cyc4 :=
    perm4_ext (fin4_forall _ rfl rfl rfl rfl)
  have htw : b4FullTwist rep = sym4Group.one := by
    rw [← (b4_props sym4Group rep).2.2.2.2.2.2.1, ha_eq]
    exact perm4_ext (fin4_forall _ rfl rfl rfl rfl)
  let r : B4CentralRep sym4Group :=
    { toB4Rep := rep
      twist_one := htw }
  refine ⟨r, perm4_ext (fin4_forall _ rfl rfl rfl rfl), ?_, ?_⟩
  · intro h
    have h0 : (r.s1.toFun 0).val = (sym4Group.one.toFun 0).val :=
      congrArg (fun p : Perm4 => (p.toFun 0).val) h
    exact absurd h0 (by decide : (1 : Nat) ≠ 0)
  · intro h
    have h0 :
        ((gPow sym4Group (sym4Group.mul (sym4Group.mul r.s1 r.s2) r.s3) 2).toFun 0).val =
          (sym4Group.one.toFun 0).val :=
      congrArg (fun p : Perm4 => (p.toFun 0).val) h
    exact absurd h0 (by decide : (2 : Nat) ≠ 0)

end OMA.P_mo_404499

theorem OMA.solution : type_of% @OMA.S_mo_404499.main :=
  ⟨OMA.P_mo_404499.part1_coxeter_classification,
   OMA.P_mo_404499.part2_b3_central,
   OMA.P_mo_404499.part3_b4_central,
   OMA.P_mo_404499.part4_s4_witness⟩
