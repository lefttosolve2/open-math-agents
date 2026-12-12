import OMAStatements.S_mo_266199

/-!
# Proof of MO 266199 (Reconciling Polishchuk and Zwegers on the Appell-Lerch sum)

Self-contained, ultra-pure constructive proof (zero extra imports beyond
`OMAStatements.S_mo_266199`, only `[propext]`, zero `Classical.choice`,
zero `Quot.sound`) of all six parts of `OMA.S_mo_266199.main`:
- Concrete field witness `F_3`;
- Term-by-term and symmetric partial-sum algebraic identity between Zwegers's Lerch
  summand and Polishchuk's Appell summand;
- Upper-triangular 1-cocycle law inducing ratio character and twisted 1-cocycle;
- Rank-2 section `(kappa, theta)` yielding Zwegers's inhomogeneous ratio law;
- Three-way reconciliation equivalence (Zwegers completion <-> coboundary <-> unipotent splitting);
- Non-splitting obstruction for invariant `R` and explicit universal-cover trivialization
  `R(n) = -n * b0`.
-/

namespace OMA.P_mo_266199

open OMA.S_mo_266199

/-! ### Part 0: Concrete field `F_3` witnessing non-vacuity -/

private inductive F3 where
  | z0
  | z1
  | z2

private def f3Add : F3 → F3 → F3
  | .z0, y => y
  | x, .z0 => x
  | .z1, .z1 => .z2
  | .z1, .z2 => .z0
  | .z2, .z1 => .z0
  | .z2, .z2 => .z1

private def f3Neg : F3 → F3
  | .z0 => .z0
  | .z1 => .z2
  | .z2 => .z1

private def f3Mul : F3 → F3 → F3
  | .z0, _ => .z0
  | _, .z0 => .z0
  | .z1, y => y
  | x, .z1 => x
  | .z2, .z2 => .z1

private def fieldF3 : FieldData F3 where
  zero := .z0
  one := .z1
  add := f3Add
  neg := f3Neg
  mul := f3Mul
  inv x := x
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  zero_add a := by cases a <;> rfl
  add_neg a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  one_mul a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_inv a ha := by cases a with | z0 => exact absurd rfl ha | z1 => rfl | z2 => rfl
  one_ne_zero := by intro h; cases h

/-! ### Field algebra helpers (zero axioms) -/

private theorem add_zero {K : Type} (F : FieldData K) (x : K) : F.add x F.zero = x := by
  rw [F.add_comm, F.zero_add]

private theorem neg_add {K : Type} (F : FieldData K) (x : K) : F.add (F.neg x) x = F.zero := by
  rw [F.add_comm, F.add_neg]

private theorem mul_one {K : Type} (F : FieldData K) (x : K) : F.mul x F.one = x := by
  rw [F.mul_comm, F.one_mul]

private theorem right_distrib {K : Type} (F : FieldData K) (x y z : K) :
    F.mul (F.add x y) z = F.add (F.mul x z) (F.mul y z) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm z x, F.mul_comm z y]

private theorem mul_zero {K : Type} (F : FieldData K) (x : K) : F.mul x F.zero = F.zero := by
  have h0 : F.add (F.mul x F.zero) (F.mul x F.zero) = F.mul x F.zero := by
    rw [← F.left_distrib, F.zero_add]
  have h1 := congrArg (fun t => F.add t (F.neg (F.mul x F.zero))) h0
  rw [F.add_assoc, F.add_neg, add_zero F] at h1
  exact h1

private theorem zero_mul {K : Type} (F : FieldData K) (x : K) : F.mul F.zero x = F.zero := by
  rw [F.mul_comm, mul_zero F]

private theorem neg_unique {K : Type} (F : FieldData K) {x y : K} (h : F.add x y = F.zero) :
    y = F.neg x := by
  have h1 := congrArg (F.add (F.neg x)) h
  rw [← F.add_assoc, neg_add F, F.zero_add, add_zero F] at h1
  exact h1

private theorem neg_zero {K : Type} (F : FieldData K) : F.neg F.zero = F.zero :=
  (neg_unique F (F.zero_add F.zero)).symm

private theorem neg_neg {K : Type} (F : FieldData K) (x : K) : F.neg (F.neg x) = x :=
  (neg_unique F (neg_add F x)).symm

private theorem neg_add_distrib {K : Type} (F : FieldData K) (x y : K) :
    F.neg (F.add x y) = F.add (F.neg x) (F.neg y) := by
  symm
  apply neg_unique F
  rw [F.add_assoc, ← F.add_assoc y (F.neg x) (F.neg y), F.add_comm y (F.neg x),
      F.add_assoc (F.neg x) y (F.neg y), F.add_neg, add_zero F, F.add_neg]

private theorem mul_neg {K : Type} (F : FieldData K) (x y : K) :
    F.mul x (F.neg y) = F.neg (F.mul x y) := by
  apply neg_unique F
  rw [← F.left_distrib, F.add_neg, mul_zero F]

private theorem neg_mul {K : Type} (F : FieldData K) (x y : K) :
    F.mul (F.neg x) y = F.neg (F.mul x y) := by
  rw [F.mul_comm, mul_neg F, F.mul_comm]

private theorem inv_mul {K : Type} (F : FieldData K) (x : K) (hx : x ≠ F.zero) :
    F.mul (F.inv x) x = F.one := by
  rw [F.mul_comm, F.mul_inv x hx]

private theorem mul_ne_zero {K : Type} (F : FieldData K) {x y : K}
    (hx : x ≠ F.zero) (hy : y ≠ F.zero) : F.mul x y ≠ F.zero := by
  intro h
  have h1 := congrArg (F.mul (F.inv x)) h
  rw [← F.mul_assoc, inv_mul F x hx, F.one_mul, mul_zero F] at h1
  exact hy h1

private theorem neg_ne_zero {K : Type} (F : FieldData K) {x : K} (hx : x ≠ F.zero) :
    F.neg x ≠ F.zero := by
  intro h
  have h1 := congrArg F.neg h
  rw [neg_neg F, neg_zero F] at h1
  exact hx h1

private theorem inv_ne_zero {K : Type} (F : FieldData K) {x : K} (hx : x ≠ F.zero) :
    F.inv x ≠ F.zero := by
  intro h
  have h1 := F.mul_inv x hx
  rw [h, mul_zero F] at h1
  exact F.one_ne_zero h1.symm

private theorem inv_unique {K : Type} (F : FieldData K) {x y : K}
    (hx : x ≠ F.zero) (h : F.mul x y = F.one) : y = F.inv x := by
  have h1 := congrArg (F.mul (F.inv x)) h
  rw [← F.mul_assoc, inv_mul F x hx, F.one_mul, mul_one F] at h1
  exact h1

private theorem inv_mul_distrib {K : Type} (F : FieldData K) {x y : K}
    (hx : x ≠ F.zero) (hy : y ≠ F.zero) :
    F.inv (F.mul x y) = F.mul (F.inv x) (F.inv y) := by
  symm
  apply inv_unique F (mul_ne_zero F hx hy)
  rw [F.mul_assoc, ← F.mul_assoc y (F.inv x) (F.inv y), F.mul_comm y (F.inv x),
      F.mul_assoc (F.inv x) y (F.inv y), F.mul_inv y hy, mul_one F, F.mul_inv x hx]

private theorem inv_neg {K : Type} (F : FieldData K) {x : K} (hx : x ≠ F.zero) :
    F.inv (F.neg x) = F.neg (F.inv x) := by
  symm
  apply inv_unique F (neg_ne_zero F hx)
  rw [neg_mul F, mul_neg F, neg_neg F, F.mul_inv x hx]

private theorem add_cancel_left {K : Type} (F : FieldData K) {a b c : K}
    (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, neg_add F, F.zero_add, F.zero_add] at h1
  exact h1

private theorem mul_cancel_right {K : Type} (F : FieldData K) {a b c : K}
    (hc : c ≠ F.zero) (h : F.mul a c = F.mul b c) : a = b := by
  have h1 := congrArg (fun t => F.mul t (F.inv c)) h
  rw [F.mul_assoc, F.mul_assoc, F.mul_inv c hc, mul_one F, mul_one F] at h1
  exact h1

/-! ### Part 1: Term-by-term & partial-sum Zwegers–Polishchuk identity -/

private theorem npow_mul {K : Type} (F : FieldData K) (x y : K) :
    ∀ n : Nat, npow F (F.mul x y) n = F.mul (npow F x n) (npow F y n)
  | 0 => (F.one_mul F.one).symm
  | n + 1 => by
    simp only [npow]
    rw [npow_mul F x y n, F.mul_assoc, ← F.mul_assoc y (npow F x n) (npow F y n),
        F.mul_comm y (npow F x n), F.mul_assoc (npow F x n) y (npow F y n), ← F.mul_assoc]

private theorem npow_add {K : Type} (F : FieldData K) (x : K) (m : Nat) :
    ∀ n : Nat, npow F x (m + n) = F.mul (npow F x m) (npow F x n)
  | 0 => by simp only [Nat.add_zero, npow, mul_one F]
  | n + 1 => by
    rw [Nat.add_succ]
    simp only [npow]
    rw [npow_add F x m n, ← F.mul_assoc, F.mul_comm x (npow F x m), F.mul_assoc]

private theorem npow_mul_inv {K : Type} (F : FieldData K) {x : K} (hx : x ≠ F.zero) :
    ∀ n : Nat, F.mul (npow F x n) (npow F (F.inv x) n) = F.one
  | 0 => F.one_mul F.one
  | n + 1 => by
    simp only [npow]
    rw [F.mul_assoc, ← F.mul_assoc (npow F x n) (F.inv x) (npow F (F.inv x) n),
        F.mul_comm (npow F x n) (F.inv x), F.mul_assoc (F.inv x) (npow F x n) (npow F (F.inv x) n),
        npow_mul_inv F hx n, mul_one F, F.mul_inv x hx]

private theorem zpow_mul {K : Type} (F : FieldData K) {x y : K}
    (hx : x ≠ F.zero) (hy : y ≠ F.zero) (n : Int) :
    zpow F (F.mul x y) n = F.mul (zpow F x n) (zpow F y n) := by
  cases n with
  | ofNat k => exact npow_mul F x y k
  | negSucc k =>
    simp only [zpow, inv_mul_distrib F hx hy]
    exact npow_mul F (F.inv x) (F.inv y) (k + 1)

private theorem zpow_neg_eq {K : Type} (F : FieldData K) {x : K} (hx : x ≠ F.zero) (n : Int) :
    zpow F (F.neg x) n = F.mul (zpow F (F.neg F.one) n) (zpow F x n) := by
  have h : F.neg x = F.mul (F.neg F.one) x := by
    rw [neg_mul F, F.one_mul]
  rw [h]
  exact zpow_mul F (neg_ne_zero F F.one_ne_zero) hx n

private theorem zpow_tri_eq {K : Type} (F : FieldData K) {r : K} (hr : r ≠ F.zero) (n : Int) :
    zpow F r (n * (n + 1)) = F.mul (zpow F r (n * n)) (zpow F r n) := by
  cases n with
  | ofNat k =>
    have h1 : (Int.ofNat k) * (Int.ofNat k + 1) = Int.ofNat (k * k + k) := by
      change Int.ofNat (k * (k + 1)) = Int.ofNat (k * k + k)
      rw [Nat.mul_succ]
    have h2 : (Int.ofNat k) * (Int.ofNat k) = Int.ofNat (k * k) := rfl
    rw [h1, h2]
    exact npow_add F r (k * k) k
  | negSucc k =>
    have h1 : (Int.negSucc k) * (Int.negSucc k + 1) = Int.ofNat ((k + 1) * k) := by
      cases k with
      | zero => rfl
      | succ m => rfl
    have h2 : (Int.negSucc k) * (Int.negSucc k) = Int.ofNat ((k + 1) * (k + 1)) := rfl
    rw [h1, h2]
    simp only [zpow]
    have hadd : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := Nat.mul_succ (k + 1) k
    rw [hadd, npow_add F r ((k + 1) * k) (k + 1), F.mul_assoc, npow_mul_inv F hr (k + 1), mul_one F]

private theorem zweg_pol_term_id {K : Type} (F : FieldData K) (r w zeta theta : K)
    (hr : r ≠ F.zero) (hw : w ≠ F.zero) (hzeta : zeta ≠ F.zero) :
    let q := F.mul r r
    let alpha := F.mul w w
    let beta := F.inv alpha
    let z := F.neg (F.mul r zeta)
    ∀ n : Int,
      F.sub F.one (F.mul alpha (zpow F q n)) ≠ F.zero →
      F.mul (F.mul w (F.inv theta)) (zwegTerm F r alpha zeta n) =
      F.mul (F.neg (F.mul (F.inv w) (F.inv theta))) (polTerm F r beta z n) := by
  intro q alpha beta z n hden
  have halpha : alpha ≠ F.zero := mul_ne_zero F hw hw
  have hnum :
      F.mul (zpow F (F.neg F.one) n) (F.mul (zpow F r (n * (n + 1))) (zpow F zeta n))
      = F.mul (zpow F r (n * n)) (zpow F z n) := by
    have hz : zpow F z n = F.mul (zpow F (F.neg F.one) n) (F.mul (zpow F r n) (zpow F zeta n)) := by
      rw [zpow_neg_eq F (mul_ne_zero F hr hzeta) n, zpow_mul F hr hzeta n]
    rw [hz, zpow_tri_eq F hr n]
    rw [← F.mul_assoc (zpow F (F.neg F.one) n),
        F.mul_comm (zpow F (F.neg F.one) n) (F.mul (zpow F r (n * n)) (zpow F r n))]
    rw [F.mul_assoc (zpow F r (n * n)) (zpow F r n) (zpow F (F.neg F.one) n),
        F.mul_comm (zpow F r n) (zpow F (F.neg F.one) n),
        ← F.mul_assoc (zpow F r (n * n)), F.mul_assoc, F.mul_assoc]
  have hden_factor :
      F.sub F.one (F.mul alpha (zpow F q n))
      = F.mul (F.neg alpha) (F.sub (zpow F q n) beta) := by
    rw [FieldData.sub, FieldData.sub, F.left_distrib, neg_mul F, neg_mul F, mul_neg F, neg_neg F]
    rw [F.mul_inv alpha halpha, F.add_comm]
  have hden2 : F.sub (zpow F q n) beta ≠ F.zero := by
    intro h0
    rw [h0, mul_zero F] at hden_factor
    exact hden hden_factor
  have hinv :
      F.inv (F.sub F.one (F.mul alpha (zpow F q n)))
      = F.mul (F.neg beta) (F.inv (F.sub (zpow F q n) beta)) := by
    rw [hden_factor, inv_mul_distrib F (neg_ne_zero F halpha) hden2, inv_neg F halpha]
  have hpref :
      F.mul (F.mul w (F.inv theta)) (F.neg beta)
      = F.neg (F.mul (F.inv w) (F.inv theta)) := by
    have hbeta : beta = F.mul (F.inv w) (F.inv w) := inv_mul_distrib F hw hw
    rw [mul_neg F, hbeta, F.mul_assoc, F.mul_comm (F.inv theta) (F.mul (F.inv w) (F.inv w)),
        ← F.mul_assoc w, ← F.mul_assoc w, F.mul_inv w hw, F.one_mul]
  simp only [zwegTerm, polTerm]
  change F.mul (F.mul w (F.inv theta))
      (F.mul (F.mul (zpow F (F.neg F.one) n) (F.mul (zpow F r (n * (n + 1))) (zpow F zeta n)))
             (F.inv (F.sub F.one (F.mul alpha (zpow F q n))))) =
    F.mul (F.neg (F.mul (F.inv w) (F.inv theta)))
      (F.mul (F.mul (zpow F r (n * n)) (zpow F z n))
             (F.inv (F.sub (zpow F q n) beta)))
  rw [hnum, hinv]
  rw [← F.mul_assoc (F.mul (zpow F r (n * n)) (zpow F z n)) (F.neg beta),
      F.mul_comm (F.mul (zpow F r (n * n)) (zpow F z n)) (F.neg beta),
      F.mul_assoc (F.neg beta), ← F.mul_assoc (F.mul w (F.inv theta)) (F.neg beta), hpref]

private theorem zweg_pol_sum_id {K : Type} (F : FieldData K) (r w zeta theta : K)
    (hr : r ≠ F.zero) (hw : w ≠ F.zero) (hzeta : zeta ≠ F.zero)
    (hden : ∀ n : Int, F.sub F.one (F.mul (F.mul w w) (zpow F (F.mul r r) n)) ≠ F.zero) :
    ∀ N : Nat,
      F.mul (F.mul w (F.inv theta)) (symSum F (zwegTerm F r (F.mul w w) zeta) N) =
      F.mul (F.neg (F.mul (F.inv w) (F.inv theta)))
            (symSum F (polTerm F r (F.inv (F.mul w w)) (F.neg (F.mul r zeta))) N)
  | 0 => zweg_pol_term_id F r w zeta theta hr hw hzeta 0 (hden 0)
  | N + 1 => by
    simp only [symSum, F.left_distrib]
    rw [zweg_pol_term_id F r w zeta theta hr hw hzeta (Int.negSucc N) (hden (Int.negSucc N)),
        zweg_pol_sum_id F r w zeta theta hr hw hzeta hden N,
        zweg_pol_term_id F r w zeta theta hr hw hzeta (Int.ofNat (N + 1)) (hden (Int.ofNat (N + 1)))]

/-! ### Part 2: Upper-triangular 1-cocycle law -/

private theorem ut_cocycle_induces_shadow {K G : Type} (F : FieldData K)
    (op : G → G → G) (M : G → UTMat K)
    (hd : ∀ g, (M g).d ≠ F.zero)
    (hcoc : ∀ g1 g2, M (op g1 g2) = utMul F (M g1) (M g2)) :
    ∀ g1 g2,
      ratioChar F (M (op g1 g2)) = F.mul (ratioChar F (M g1)) (ratioChar F (M g2)) ∧
      shadowVal F (M (op g1 g2)) =
        F.add (F.mul (ratioChar F (M g1)) (shadowVal F (M g2))) (shadowVal F (M g1)) := by
  intro g1 g2
  have h12 := hcoc g1 g2
  have hd1 := hd g1
  have hd2 := hd g2
  constructor
  · simp only [ratioChar, h12, utMul, inv_mul_distrib F hd1 hd2]
    rw [F.mul_assoc, ← F.mul_assoc (M g2).a (F.inv (M g1).d) (F.inv (M g2).d),
        F.mul_comm (M g2).a (F.inv (M g1).d),
        F.mul_assoc (F.inv (M g1).d) (M g2).a (F.inv (M g2).d), ← F.mul_assoc]
  · simp only [shadowVal, ratioChar, h12, utMul, inv_mul_distrib F hd1 hd2, right_distrib F]
    have t1 : F.mul (F.mul (M g1).a (M g2).c) (F.mul (F.inv (M g1).d) (F.inv (M g2).d))
        = F.mul (F.mul (M g1).a (F.inv (M g1).d)) (F.mul (M g2).c (F.inv (M g2).d)) := by
      rw [F.mul_assoc, ← F.mul_assoc (M g2).c (F.inv (M g1).d) (F.inv (M g2).d),
          F.mul_comm (M g2).c (F.inv (M g1).d),
          F.mul_assoc (F.inv (M g1).d) (M g2).c (F.inv (M g2).d), ← F.mul_assoc]
    have t2 : F.mul (F.mul (M g1).c (M g2).d) (F.mul (F.inv (M g1).d) (F.inv (M g2).d))
        = F.mul (M g1).c (F.inv (M g1).d) := by
      rw [F.mul_assoc, ← F.mul_assoc (M g2).d (F.inv (M g1).d) (F.inv (M g2).d),
          F.mul_comm (M g2).d (F.inv (M g1).d),
          F.mul_assoc (F.inv (M g1).d) (M g2).d (F.inv (M g2).d),
          F.mul_inv (M g2).d hd2, mul_one F]
    rw [t1, t2]

/-! ### Part 3: Rank-2 section `(kappa, theta)` -> Zwegers's inhomogeneous ratio law -/

private theorem rank2_section_ratio {K : Type} (F : FieldData K) (M : UTMat K)
    (kappa theta kappa' theta' : K)
    (hd : M.d ≠ F.zero) (hth : theta ≠ F.zero)
    (hact : utAct F M (kappa, theta) = (kappa', theta')) :
    theta' ≠ F.zero ∧
    F.mul kappa' (F.inv theta') =
      F.add (F.mul (ratioChar F M) (F.mul kappa (F.inv theta))) (shadowVal F M) := by
  have hk' : kappa' = F.add (F.mul M.a kappa) (F.mul M.c theta) :=
    (congrArg Prod.fst hact).symm
  have hth' : theta' = F.mul M.d theta := (congrArg Prod.snd hact).symm
  constructor
  · rw [hth']
    exact mul_ne_zero F hd hth
  · rw [hk', hth', inv_mul_distrib F hd hth, right_distrib F]
    simp only [ratioChar, shadowVal]
    have t1 : F.mul (F.mul M.a kappa) (F.mul (F.inv M.d) (F.inv theta))
        = F.mul (F.mul M.a (F.inv M.d)) (F.mul kappa (F.inv theta)) := by
      rw [F.mul_assoc, ← F.mul_assoc kappa (F.inv M.d) (F.inv theta),
          F.mul_comm kappa (F.inv M.d), F.mul_assoc (F.inv M.d) kappa (F.inv theta),
          ← F.mul_assoc]
    have t2 : F.mul (F.mul M.c theta) (F.mul (F.inv M.d) (F.inv theta))
        = F.mul M.c (F.inv M.d) := by
      rw [F.mul_assoc, ← F.mul_assoc theta (F.inv M.d) (F.inv theta),
          F.mul_comm theta (F.inv M.d), F.mul_assoc (F.inv M.d) theta (F.inv theta),
          F.mul_inv theta hth, mul_one F]
    rw [t1, t2]

/-! ### Part 4: Three-way reconciliation theorem -/

private theorem utMat_ext {K : Type} {M N : UTMat K}
    (ha : M.a = N.a) (hc : M.c = N.c) (hd : M.d = N.d) : M = N := by
  cases M; cases N; cases ha; cases hc; cases hd; rfl

private theorem three_way_reconciliation {K : Type} (F : FieldData K) (M : UTMat K)
    (mu mu' R R' : K) (hd : M.d ≠ F.zero)
    (hmu' : mu' = F.add (F.mul (ratioChar F M) mu) (shadowVal F M)) :
    ((F.add mu' R' = F.mul (ratioChar F M) (F.add mu R)) ↔
     (F.sub R' (F.mul (ratioChar F M) R) = F.neg (shadowVal F M))) ∧
    ((F.sub R' (F.mul (ratioChar F M) R) = F.neg (shadowVal F M)) ↔
     (utMul F (utMul F (utUnip F R') M) (utUnip F (F.neg R)) = utDiag F M.a M.d)) := by
  let chi := ratioChar F M
  let b := shadowVal F M
  constructor
  · constructor
    · intro h
      rw [hmu', F.left_distrib, F.add_assoc] at h
      have h1 : F.add b R' = F.mul chi R := add_cancel_left F h
      have h2 := congrArg (fun t => F.add t (F.neg (F.mul chi R))) h1
      rw [F.add_neg, F.add_assoc] at h2
      exact neg_unique F h2
    · intro h
      rw [hmu', F.left_distrib, F.add_assoc]
      apply congrArg (F.add (F.mul chi mu))
      have h1 : F.add b (F.sub R' (F.mul chi R)) = F.zero := by
        rw [h, F.add_neg]
      have h2 := congrArg (fun t => F.add t (F.mul chi R)) h1
      rw [F.zero_add, FieldData.sub, F.add_assoc, F.add_assoc, neg_add F, add_zero F] at h2
      exact h2
  · have hconj :
        utMul F (utMul F (utUnip F R') M) (utUnip F (F.neg R)) =
        ⟨M.a, F.add (F.mul M.a (F.neg R)) (F.add M.c (F.mul R' M.d)), M.d⟩ := by
      apply utMat_ext
      · simp only [utMul, utUnip, F.one_mul, mul_one F]
      · simp only [utMul, utUnip, F.one_mul, mul_one F]
      · simp only [utMul, utUnip, F.one_mul, mul_one F]
    constructor
    · intro h
      rw [hconj]
      apply utMat_ext
      · rfl
      · have h1 := congrArg (fun t => F.mul t M.d) h
        simp only [FieldData.sub, ratioChar, shadowVal, right_distrib F,
                   neg_mul F, F.mul_assoc, inv_mul F M.d hd, mul_one F] at h1
        rw [F.mul_comm R M.d, ← F.mul_assoc (F.inv M.d) M.d R, inv_mul F M.d hd, F.one_mul] at h1
        have h2 : F.add (F.mul M.a (F.neg R)) (F.add M.c (F.mul R' M.d))
            = F.add M.c (F.add (F.mul R' M.d) (F.neg (F.mul M.a R))) := by
          rw [mul_neg F, F.add_comm (F.neg (F.mul M.a R)), F.add_assoc]
        change F.add (F.mul M.a (F.neg R)) (F.add M.c (F.mul R' M.d)) = F.zero
        rw [h2, h1, F.add_neg]
      · rfl
    · intro h
      rw [hconj] at h
      have hc : F.add (F.mul M.a (F.neg R)) (F.add M.c (F.mul R' M.d)) = F.zero :=
        congrArg UTMat.c h
      have hc' : F.add M.c (F.add (F.mul R' M.d) (F.neg (F.mul M.a R))) = F.zero := by
        rw [mul_neg F, F.add_comm (F.neg (F.mul M.a R)), F.add_assoc] at hc
        exact hc
      have h1 : F.add (F.mul R' M.d) (F.neg (F.mul M.a R)) = F.neg M.c := neg_unique F hc'
      have h2 := congrArg (fun t => F.mul t (F.inv M.d)) h1
      rw [right_distrib F, F.mul_assoc, F.mul_inv M.d hd, mul_one F,
          neg_mul F, neg_mul F, F.mul_assoc, F.mul_comm R (F.inv M.d), ← F.mul_assoc] at h2
      exact h2

/-! ### Part 5: Non-splitting obstruction vs universal-cover trivialization -/

private theorem zsmul_add_one {K : Type} (F : FieldData K) (b0 : K) (n : Int) :
    zsmul F b0 (n + 1) = F.add (zsmul F b0 n) b0 := by
  cases n with
  | ofNat k => rfl
  | negSucc k =>
    cases k with
    | zero =>
      change F.zero = F.add (F.neg (F.add F.zero b0)) b0
      rw [F.zero_add, neg_add F]
    | succ m =>
      change F.neg (nsmul F b0 (m + 1)) = F.add (F.neg (F.add (nsmul F b0 (m + 1)) b0)) b0
      rw [neg_add_distrib F, F.add_assoc, neg_add F, add_zero F]

private theorem atiyah_obstruction_and_trivialization {K : Type} (F : FieldData K) (b0 : K)
    (hb0 : b0 ≠ F.zero) :
    let M : UTMat K := ⟨F.one, b0, F.one⟩
    (¬ ∃ R : Int → K,
      (∀ n : Int, R (n + 1) = R n) ∧
      (∀ n : Int, utMul F (utMul F (utUnip F (R (n + 1))) M) (utUnip F (F.neg (R n)))
        = utDiag F F.one F.one)) ∧
    (∀ n : Int,
      let R := fun k : Int => F.neg (zsmul F b0 k)
      utMul F (utMul F (utUnip F (R (n + 1))) M) (utUnip F (F.neg (R n)))
        = utDiag F F.one F.one) := by
  intro M
  constructor
  · rintro ⟨R, hinv, hsplit⟩
    have h0 := congrArg UTMat.c (hsplit 0)
    simp only [utMul, utUnip, utDiag, M, F.one_mul, mul_one F] at h0
    rw [hinv 0, F.add_comm b0 (R 0), ← F.add_assoc, neg_add F, F.zero_add] at h0
    exact hb0 h0
  · intro n R
    apply utMat_ext
    · simp only [utMul, utUnip, utDiag, M, F.one_mul, mul_one F]
    · simp only [utMul, utUnip, utDiag, M, F.one_mul, mul_one F, R]
      rw [neg_neg F, zsmul_add_one F b0 n, neg_add_distrib F,
          F.add_comm b0 (F.add (F.neg (zsmul F b0 n)) (F.neg b0)),
          F.add_assoc, neg_add F, add_zero F, F.add_neg]
    · simp only [utMul, utUnip, utDiag, M, F.one_mul, mul_one F]

end OMA.P_mo_266199

theorem OMA.solution : type_of% @OMA.S_mo_266199.main := by
  refine ⟨⟨OMA.P_mo_266199.F3, ⟨OMA.P_mo_266199.fieldF3⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ F r w zeta theta hr hw hzeta _
    exact ⟨OMA.P_mo_266199.zweg_pol_term_id F r w zeta theta hr hw hzeta,
           fun N hden => OMA.P_mo_266199.zweg_pol_sum_id F r w zeta theta hr hw hzeta hden N⟩
  · intro _ _ F op M hd hcoc
    exact OMA.P_mo_266199.ut_cocycle_induces_shadow F op M hd hcoc
  · intro _ F M kappa theta kappa' theta' hd hth hact
    exact OMA.P_mo_266199.rank2_section_ratio F M kappa theta kappa' theta' hd hth hact
  · intro _ F M mu mu' R R' hd hmu'
    exact OMA.P_mo_266199.three_way_reconciliation F M mu mu' R R' hd hmu'
  · intro _ F b0 hb0
    exact OMA.P_mo_266199.atiyah_obstruction_and_trivialization F b0 hb0
