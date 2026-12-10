import OMAStatements.S_mo_52352

namespace OMA.P_mo_52352

open OMA.S_mo_52352

-- ============================================================================
-- General CommRing & FieldStruct helpers
-- ============================================================================

private theorem ring_add_right_neg (R : CommRing) (x : R.Carrier) :
    R.add x (R.neg x) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem ring_neg_zero (R : CommRing) : R.neg R.zero = R.zero := by
  have h := R.add_left_neg R.zero
  rw [R.add_zero] at h
  exact h

private theorem ring_neg_neg (R : CommRing) (x : R.Carrier) :
    R.neg (R.neg x) = x := by
  have h := congrArg (fun z => R.add z x) (R.add_left_neg (R.neg x))
  rw [R.add_assoc, R.add_left_neg, R.add_zero, R.zero_add] at h
  exact h

private theorem ring_neg_add (R : CommRing) (x y : R.Carrier) :
    R.neg (R.add x y) = R.add (R.neg x) (R.neg y) := by
  have hsum : R.add (R.add (R.neg x) (R.neg y)) (R.add x y) = R.zero := by
    rw [R.add_assoc, ← R.add_assoc (R.neg y), R.add_comm (R.neg y), R.add_assoc x,
        R.add_left_neg, R.add_zero, R.add_left_neg]
  have h0 := congrArg (fun z => R.add z (R.neg (R.add x y))) hsum
  rw [R.add_assoc, ring_add_right_neg, R.add_zero, R.zero_add] at h0
  exact h0.symm

private theorem ring_right_distrib (R : CommRing) (x y z : R.Carrier) :
    R.mul (R.add x y) z = R.add (R.mul x z) (R.mul y z) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm z x, R.mul_comm z y]

private theorem ring_mul_zero (R : CommRing) (x : R.Carrier) :
    R.mul x R.zero = R.zero := by
  have h : R.add (R.mul x R.zero) (R.mul x R.zero) = R.mul x R.zero := by
    rw [← R.left_distrib, R.add_zero]
  have h0 := congrArg (fun z => R.add (R.neg (R.mul x R.zero)) z) h
  rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h0
  exact h0

private theorem ring_zero_mul (R : CommRing) (x : R.Carrier) :
    R.mul R.zero x = R.zero := by
  rw [R.mul_comm, ring_mul_zero]

private theorem ring_mul_neg (R : CommRing) (x y : R.Carrier) :
    R.mul x (R.neg y) = R.neg (R.mul x y) := by
  have hsum : R.add (R.mul x (R.neg y)) (R.mul x y) = R.zero := by
    rw [← R.left_distrib, R.add_left_neg, ring_mul_zero]
  have h0 := congrArg (fun z => R.add z (R.neg (R.mul x y))) hsum
  rw [R.add_assoc, ring_add_right_neg, R.add_zero, R.zero_add] at h0
  exact h0

private theorem ring_neg_mul (R : CommRing) (x y : R.Carrier) :
    R.mul (R.neg x) y = R.neg (R.mul x y) := by
  rw [R.mul_comm, ring_mul_neg, R.mul_comm]

private theorem field_mul_eq_zero (F : FieldStruct) (a b : F.Carrier)
    (h : F.mul a b = F.zero) (ha : a ≠ F.zero) : b = F.zero := by
  have h1 := congrArg (fun z => F.mul (F.inv a) z) h
  rw [← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha,
      F.one_mul, ring_mul_zero F.toCommRing] at h1
  exact h1

private def natCast (R : CommRing) : Nat → R.Carrier
  | 0 => R.zero
  | n + 1 => R.add (natCast R n) R.one

private def intCast (R : CommRing) : Int → R.Carrier
  | Int.ofNat n => natCast R n
  | Int.negSucc n => R.neg (natCast R (n + 1))

private theorem natCast_add (R : CommRing) (m n : Nat) :
    natCast R (m + n) = R.add (natCast R m) (natCast R n) := by
  induction n with
  | zero => dsimp only [natCast]; rw [Nat.add_zero, R.add_zero]
  | succ n ih =>
    change R.add (natCast R (m + n)) R.one = R.add (natCast R m) (R.add (natCast R n) R.one)
    rw [ih, R.add_assoc]

private theorem natCast_mul (R : CommRing) (m n : Nat) :
    natCast R (m * n) = R.mul (natCast R m) (natCast R n) := by
  induction n with
  | zero => dsimp only [natCast]; rw [Nat.mul_zero, ring_mul_zero]; rfl
  | succ n ih =>
    rw [Nat.mul_succ, natCast_add, ih]
    dsimp only [natCast]
    rw [R.left_distrib, R.mul_one]

private theorem intCast_ofNat (R : CommRing) (n : Nat) :
    intCast R (n : Int) = natCast R n := rfl

private theorem intCast_neg (R : CommRing) (a : Int) :
    intCast R (-a) = R.neg (intCast R a) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero =>
      change R.zero = R.neg R.zero
      exact (ring_neg_zero R).symm
    | succ k => rfl
  | negSucc k =>
    change natCast R (k + 1) = R.neg (R.neg (natCast R (k + 1)))
    exact (ring_neg_neg R (natCast R (k + 1))).symm

private theorem intCast_add (R : CommRing) (a b : Int) :
    intCast R (a + b) = R.add (intCast R a) (intCast R b) := by
  have hsub : ∀ m n : Nat,
      intCast R ((m : Int) - (n : Int)) = R.add (natCast R m) (R.neg (natCast R n)) := by
    intro m n
    by_cases h : n ≤ m
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
      have heq : ((m : Int) - (n : Int)) = (k : Int) := by omega
      rw [heq, intCast_ofNat, hk, natCast_add, R.add_comm (natCast R n),
          R.add_assoc, ring_add_right_neg, R.add_zero]
    · have hlt : m + 1 ≤ n := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hlt
      have heq : ((m : Int) - (n : Int)) = -((k + 1 : Nat) : Int) := by omega
      rw [heq, intCast_neg, intCast_ofNat]
      have hnk : n = m + (k + 1) := by omega
      rw [hnk, natCast_add R m (k + 1), ring_neg_add, ← R.add_assoc, ring_add_right_neg, R.zero_add]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact natCast_add R m n
    | negSucc n =>
      have heq : (Int.ofNat m + Int.negSucc n : Int) = (m : Int) - ((n + 1 : Nat) : Int) := by
        change (m : Int) + -((n + 1 : Nat) : Int) = (m : Int) - ((n + 1 : Nat) : Int)
        omega
      rw [heq]
      exact hsub m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      have heq : (Int.negSucc m + Int.ofNat n : Int) = (n : Int) - ((m + 1 : Nat) : Int) := by
        change -((m + 1 : Nat) : Int) + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int)
        omega
      rw [heq, R.add_comm]
      exact hsub n (m + 1)
    | negSucc n =>
      have heq : (Int.negSucc m + Int.negSucc n : Int) = -(((m + 1) + (n + 1) : Nat) : Int) := by
        change -((m + 1 : Nat) : Int) + -((n + 1 : Nat) : Int) = -(((m + 1) + (n + 1) : Nat) : Int)
        omega
      rw [heq, intCast_neg, intCast_ofNat, natCast_add, ring_neg_add]
      rfl

private theorem intCast_mul (R : CommRing) (a b : Int) :
    intCast R (a * b) = R.mul (intCast R a) (intCast R b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact natCast_mul R m n
    | negSucc n =>
      have heq : (Int.ofNat m * Int.negSucc n : Int) = -(Int.ofNat (m * (n + 1))) := by
        change Int.ofNat m * -(Int.ofNat (n + 1)) = -(Int.ofNat (m * (n + 1)))
        rw [Int.mul_neg]
        rfl
      rw [heq, intCast_neg]
      dsimp only [intCast]
      rw [natCast_mul, ring_mul_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have heq : (Int.negSucc m * Int.ofNat n : Int) = -(Int.ofNat ((m + 1) * n)) := by
        change -(Int.ofNat (m + 1)) * Int.ofNat n = -(Int.ofNat ((m + 1) * n))
        rw [Int.neg_mul]
        rfl
      rw [heq, intCast_neg]
      dsimp only [intCast]
      rw [natCast_mul, ring_neg_mul]
    | negSucc n =>
      have heq : (Int.negSucc m * Int.negSucc n : Int) = Int.ofNat ((m + 1) * (n + 1)) := by
        change -(Int.ofNat (m + 1)) * -(Int.ofNat (n + 1)) = Int.ofNat ((m + 1) * (n + 1))
        rw [Int.neg_mul_neg]
        rfl
      rw [heq]
      dsimp only [intCast]
      rw [natCast_mul, ring_neg_mul, ring_mul_neg, ring_neg_neg]

private theorem hom_natCast {R S : CommRing} (h : RingHom R S) (n : Nat) :
    h.toFun (natCast R n) = natCast S n := by
  induction n with
  | zero => exact h.map_zero
  | succ n ih =>
    dsimp only [natCast]
    rw [h.map_add, ih, h.map_one]

private theorem hom_intCast {R S : CommRing} (h : RingHom R S) (a : Int) :
    h.toFun (intCast R a) = intCast S a := by
  cases a with
  | ofNat n => exact hom_natCast h n
  | negSucc n =>
    dsimp only [intCast]
    rw [h.map_neg, hom_natCast]

-- ============================================================================
-- Polynomial list helpers
-- ============================================================================

private theorem stripZeros_idem (l : List Int) : stripZeros (stripZeros l) = stripZeros l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    dsimp only [stripZeros]
    cases h : stripZeros rest with
    | nil =>
      by_cases ha : a = 0
      · simp only [ha, ↓reduceIte, stripZeros]
      · simp only [ha, ↓reduceIte, stripZeros]
    | cons b bs =>
      rw [h] at ih
      change (match stripZeros (b :: bs) with | [] => if a = 0 then [] else [a] | r => a :: r) = a :: b :: bs
      rw [ih]

private def mkPoly (l : List Int) : intPolyRing.Carrier :=
  ⟨stripZeros l, stripZeros_idem l⟩

private theorem stripZeros_coeff (l : List Int) (k : Nat) :
    polyCoeff (stripZeros l) k = polyCoeff l k := by
  induction l generalizing k with
  | nil => rfl
  | cons a rest ih =>
    dsimp only [stripZeros]
    cases h : stripZeros rest with
    | nil =>
      by_cases ha : a = 0
      · simp only [ha, ↓reduceIte]
        cases k with
        | zero => rfl
        | succ k' => have := ih k'; rw [h] at this; exact this
      · simp only [ha, ↓reduceIte]
        cases k with
        | zero => rfl
        | succ k' => have := ih k'; rw [h] at this; exact this
    | cons b bs =>
      cases k with
      | zero => rfl
      | succ k' => have := ih k'; rw [h] at this; exact this

private theorem stripZeros_nil_of_zero (l : List Int) (h : ∀ k, polyCoeff l k = 0) :
    stripZeros l = [] := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    have hc0 : c = 0 := h 0
    have hcs : stripZeros cs = [] := ih (fun k => h (k + 1))
    dsimp only [stripZeros]
    rw [hcs, hc0]
    rfl

private theorem list_eq_of_norm_coeff (l1 l2 : List Int)
    (h1 : stripZeros l1 = l1) (h2 : stripZeros l2 = l2)
    (hc : ∀ k, polyCoeff l1 k = polyCoeff l2 k) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b bs =>
      have h0 : (0 : Int) = b := hc 0
      subst h0
      have hbs : stripZeros bs = [] := stripZeros_nil_of_zero bs (fun k => (hc (k + 1)).symm)
      dsimp only [stripZeros] at h2
      rw [hbs] at h2
      cases h2
  | cons a as ih =>
    cases l2 with
    | nil =>
      have h0 : a = 0 := hc 0
      subst h0
      have has : stripZeros as = [] := stripZeros_nil_of_zero as (fun k => hc (k + 1))
      dsimp only [stripZeros] at h1
      rw [has] at h1
      cases h1
    | cons b bs =>
      have h0 : a = b := hc 0
      have h1' : stripZeros as = as := by
        dsimp only [stripZeros] at h1
        cases hsr : stripZeros as with
        | nil =>
          rw [hsr] at h1
          by_cases ha : a = 0
          · simp only [ha, ↓reduceIte] at h1; cases h1
          · simp only [ha, ↓reduceIte] at h1; cases h1; rfl
        | cons c cs => rw [hsr] at h1; cases h1; rfl
      have h2' : stripZeros bs = bs := by
        dsimp only [stripZeros] at h2
        cases hsr : stripZeros bs with
        | nil =>
          rw [hsr] at h2
          by_cases hb : b = 0
          · simp only [hb, ↓reduceIte] at h2; cases h2
          · simp only [hb, ↓reduceIte] at h2; cases h2; rfl
        | cons c cs => rw [hsr] at h2; cases h2; rfl
      rw [h0, ih bs h1' h2' (fun k => hc (k + 1))]

private theorem intPoly_ext (u v : intPolyRing.Carrier)
    (h : ∀ k, polyCoeff u.coeffs k = polyCoeff v.coeffs k) : u = v := by
  cases u with
  | mk ul hu =>
    cases v with
    | mk vl hv =>
      have hl := list_eq_of_norm_coeff ul vl hu hv h
      subst hl
      rfl

private theorem listAdd_coeff (xs ys : List Int) (k : Nat) :
    polyCoeff (listAdd xs ys) k = polyCoeff xs k + polyCoeff ys k := by
  induction xs generalizing ys k with
  | nil => dsimp only [listAdd, polyCoeff]; omega
  | cons x xs ih =>
    cases ys with
    | nil => dsimp only [listAdd, polyCoeff]; omega
    | cons y ys =>
      cases k with
      | zero => rfl
      | succ k' => exact ih ys k'

private theorem listNeg_coeff (xs : List Int) (k : Nat) :
    polyCoeff (listNeg xs) k = -(polyCoeff xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

private theorem listScale_coeff (a : Int) (xs : List Int) (k : Nat) :
    polyCoeff (listScale a xs) k = a * polyCoeff xs k := by
  induction xs generalizing k with
  | nil => dsimp only [listScale, polyCoeff]; rw [Int.mul_zero]
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

private theorem intPoly_add_coeff (p q : intPolyRing.Carrier) (k : Nat) :
    polyCoeff (intPolyRing.add p q).coeffs k = polyCoeff p.coeffs k + polyCoeff q.coeffs k := by
  dsimp only [intPolyRing]
  rw [stripZeros_coeff, listAdd_coeff]

private theorem intPoly_neg_coeff (p : intPolyRing.Carrier) (k : Nat) :
    polyCoeff (intPolyRing.neg p).coeffs k = -(polyCoeff p.coeffs k) := by
  dsimp only [intPolyRing]
  rw [stripZeros_coeff, listNeg_coeff]

private theorem intPoly_intCast (a : Int) : intCast intPolyRing a = mkPoly [a] := by
  have hnat : ∀ n : Nat, natCast intPolyRing n = mkPoly [(n : Int)] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      dsimp only [natCast]
      rw [ih]
      apply intPoly_ext
      intro k
      rw [intPoly_add_coeff]
      dsimp only [mkPoly, intPolyRing]
      rw [stripZeros_coeff, stripZeros_coeff]
      cases k with
      | zero => dsimp only [polyCoeff]; omega
      | succ _ => rfl
  cases a with
  | ofNat n => exact hnat n
  | negSucc n =>
    dsimp only [intCast]
    rw [hnat (n + 1)]
    apply intPoly_ext
    intro k
    rw [intPoly_neg_coeff]
    dsimp only [mkPoly]
    rw [stripZeros_coeff, stripZeros_coeff]
    cases k with
    | zero =>
      dsimp only [polyCoeff]
      change -((n + 1 : Nat) : Int) = -((n + 1 : Nat) : Int)
      rfl
    | succ _ => rfl

-- ============================================================================
-- Horner evaluation in an arbitrary CommRing R
-- ============================================================================

private def listEval (R : CommRing) (c : R.Carrier) : List Int → R.Carrier
  | [] => R.zero
  | a :: rest => R.add (intCast R a) (R.mul c (listEval R c rest))

private theorem listEval_stripZeros (R : CommRing) (c : R.Carrier) (l : List Int) :
    listEval R c (stripZeros l) = listEval R c l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    dsimp only [stripZeros]
    cases h : stripZeros rest with
    | nil =>
      rw [h] at ih
      dsimp only [listEval] at ih
      by_cases ha : a = 0
      · simp only [ha, ↓reduceIte]
        dsimp only [listEval]
        rw [← ih, ring_mul_zero, R.add_zero]
        rfl
      · simp only [ha, ↓reduceIte]
        dsimp only [listEval]
        rw [← ih]
    | cons b bs =>
      rw [h] at ih
      change R.add (intCast R a) (R.mul c (listEval R c (b :: bs))) =
        R.add (intCast R a) (R.mul c (listEval R c rest))
      rw [ih]

private theorem listEval_add (R : CommRing) (c : R.Carrier) (xs ys : List Int) :
    listEval R c (listAdd xs ys) = R.add (listEval R c xs) (listEval R c ys) := by
  induction xs generalizing ys with
  | nil => dsimp only [listAdd, listEval]; rw [R.zero_add]
  | cons x xs ih =>
    cases ys with
    | nil => dsimp only [listAdd, listEval]; rw [R.add_zero]
    | cons y ys =>
      dsimp only [listAdd, listEval]
      rw [intCast_add, ih ys, R.left_distrib]
      rw [R.add_assoc, ← R.add_assoc (intCast R y), R.add_comm (intCast R y),
          R.add_assoc (R.mul c (listEval R c xs)), ← R.add_assoc]

private theorem listEval_neg (R : CommRing) (c : R.Carrier) (xs : List Int) :
    listEval R c (listNeg xs) = R.neg (listEval R c xs) := by
  induction xs with
  | nil => dsimp only [listNeg, listEval]; exact (ring_neg_zero R).symm
  | cons x xs ih =>
    dsimp only [listNeg, listEval]
    rw [intCast_neg, ih, ring_mul_neg, ring_neg_add]

private theorem listEval_scale (R : CommRing) (c : R.Carrier) (a : Int) (xs : List Int) :
    listEval R c (listScale a xs) = R.mul (intCast R a) (listEval R c xs) := by
  induction xs with
  | nil => dsimp only [listScale, listEval]; rw [ring_mul_zero]
  | cons x xs ih =>
    dsimp only [listScale, listEval]
    rw [intCast_mul, ih, R.left_distrib, ← R.mul_assoc, R.mul_comm c (intCast R a), R.mul_assoc]

private theorem listEval_mul (R : CommRing) (c : R.Carrier) (xs ys : List Int) :
    listEval R c (listMul xs ys) = R.mul (listEval R c xs) (listEval R c ys) := by
  induction xs with
  | nil => dsimp only [listMul, listEval]; rw [ring_zero_mul]
  | cons a xs ih =>
    dsimp only [listMul]
    rw [listEval_add, listEval_scale]
    dsimp only [listEval]
    change R.add (R.mul (intCast R a) (listEval R c ys))
        (R.add R.zero (R.mul c (listEval R c (listMul xs ys)))) = _
    rw [R.zero_add, ih, ring_right_distrib, R.mul_assoc]

private def evalHom (R : CommRing) (c : R.Carrier) : RingHom intPolyRing R where
  toFun := fun p => listEval R c p.coeffs
  map_zero := rfl
  map_one := by
    dsimp only [intPolyRing, listEval, intCast, natCast]
    rw [ring_mul_zero, R.add_zero, R.zero_add]
  map_add := fun p q => by
    dsimp only [intPolyRing]
    rw [listEval_stripZeros, listEval_add]
  map_mul := fun p q => by
    dsimp only [intPolyRing]
    rw [listEval_stripZeros, listEval_mul]
  map_neg := fun p => by
    dsimp only [intPolyRing]
    rw [listEval_stripZeros, listEval_neg]

private def polyTR : intPolyRing.Carrier := polyT
private def polyT2R : intPolyRing.Carrier := polyT2

private theorem mkPoly_cons (a : Int) (rest : List Int) :
    mkPoly (a :: rest) = intPolyRing.add (mkPoly [a]) (intPolyRing.mul polyTR (mkPoly rest)) := by
  apply intPoly_ext
  intro k
  rw [intPoly_add_coeff]
  dsimp only [mkPoly, intPolyRing, polyTR, polyT]
  rw [stripZeros_coeff, stripZeros_coeff, stripZeros_coeff]
  dsimp only [listMul]
  rw [listAdd_coeff, listScale_coeff, Int.zero_mul, Int.zero_add]
  cases k with
  | zero => dsimp only [polyCoeff]; omega
  | succ k' =>
    dsimp only [polyCoeff]
    rw [listAdd_coeff, listScale_coeff, Int.one_mul, stripZeros_coeff]
    cases k' with
    | zero => dsimp only [polyCoeff]; omega
    | succ k'' =>
      dsimp only [listMul, polyCoeff]
      omega

private theorem hom_eq_evalHom {R : CommRing} (h : RingHom intPolyRing R) (p : intPolyRing.Carrier) :
    h.toFun p = listEval R (h.toFun polyTR) p.coeffs := by
  have hlist : ∀ l : List Int, h.toFun (mkPoly l) = listEval R (h.toFun polyTR) l := by
    intro l
    induction l with
    | nil => exact h.map_zero
    | cons a rest ih =>
      rw [mkPoly_cons, h.map_add, h.map_mul, ← intPoly_intCast, hom_intCast, ih]
      rfl
  have hp : p = mkPoly p.coeffs := by
    cases p with
    | mk cs hc =>
      dsimp only [mkPoly]
      congr 1
      exact hc.symm
  have h1 := hlist p.coeffs
  rw [← hp] at h1
  exact h1

-- ============================================================================
-- Part 1: Non-normality of cuspRing and integrality of intPolyRing over cuspRing
-- ============================================================================

private theorem part1_non_normal_and_integral :
    ((polyT2 ≠ intPolyRing.zero ∧
      polyCoeff polyT2.coeffs 1 = 0 ∧
      polyCoeff polyT3.coeffs 1 = 0 ∧
      intPolyRing.mul polyT polyT2 = polyT3 ∧
      intPolyRing.mul polyT polyT = polyT2 ∧
      polyCoeff polyT.coeffs 1 ≠ 0) ∧
     (∀ p : IntPoly,
      ∃ r s : cuspRing.Carrier,
        intPolyRing.add
          (intPolyRing.add (intPolyRing.mul p p) (intPolyRing.mul (cuspNorm.toFun r) p))
          (cuspNorm.toFun s) = intPolyRing.zero)) := by
  refine ⟨⟨?_, rfl, rfl, rfl, rfl, ?_⟩, ?_⟩
  · intro h
    have h2 := congrArg (fun p => polyCoeff p.coeffs 2) h
    dsimp only [polyT2, intPolyRing, polyCoeff] at h2
    omega
  · dsimp only [polyT, polyCoeff]
    omega
  · intro p
    let pR : intPolyRing.Carrier := p
    let c1 : Int := polyCoeff pR.coeffs 1
    let c1T : intPolyRing.Carrier := intPolyRing.mul (intCast intPolyRing c1) polyTR
    have hc1T_coeff1 : polyCoeff c1T.coeffs 1 = c1 := by
      dsimp only [c1T]
      rw [intPoly_intCast]
      dsimp only [intPolyRing, mkPoly, polyTR, polyT]
      rw [stripZeros_coeff]
      cases h : stripZeros [c1] with
      | nil =>
        have hc0 : c1 = 0 := by
          have := stripZeros_coeff [c1] 0
          rw [h] at this
          exact this.symm
        rw [hc0]
        rfl
      | cons a as =>
        have ha : a = c1 := by
          have := stripZeros_coeff [c1] 0
          rw [h] at this
          exact this
        have has0 : polyCoeff as 0 = 0 := by
          have := stripZeros_coeff [c1] 1
          rw [h] at this
          exact this
        dsimp only [listMul]
        rw [listAdd_coeff, listScale_coeff]
        dsimp only [polyCoeff]
        cases as with
        | nil => dsimp only [listMul, polyCoeff]; omega
        | cons b bs =>
          dsimp only [polyCoeff] at has0
          dsimp only [listMul]
          rw [listAdd_coeff, listScale_coeff, has0, Int.zero_mul]
          dsimp only [polyCoeff]
          omega
    let q : intPolyRing.Carrier := intPolyRing.add pR (intPolyRing.neg c1T)
    have hq1 : polyCoeff q.coeffs 1 = 0 := by
      dsimp only [q]
      rw [intPoly_add_coeff, intPoly_neg_coeff, hc1T_coeff1]
      omega
    let qC : cuspRing.Carrier := ⟨q, hq1⟩
    let c1sqT2 : cuspRing.Carrier :=
      ⟨intPolyRing.mul (intCast intPolyRing (c1 * c1)) polyT2R, by
        rw [intPoly_intCast]
        dsimp only [intPolyRing, mkPoly, polyT2R, polyT2]
        rw [stripZeros_coeff]
        cases h : stripZeros [c1 * c1] with
        | nil => rfl
        | cons a as =>
          have has0 : polyCoeff as 0 = 0 := by
            have := stripZeros_coeff [c1 * c1] 1
            rw [h] at this
            exact this
          dsimp only [listMul]
          rw [listAdd_coeff, listScale_coeff]
          dsimp only [polyCoeff]
          rw [Int.mul_zero, Int.zero_add]
          cases as with
          | nil => rfl
          | cons b bs =>
            dsimp only [polyCoeff] at has0
            dsimp only [listMul]
            rw [listAdd_coeff, listScale_coeff, has0, Int.zero_mul]
            rfl⟩
    let rC : cuspRing.Carrier := cuspRing.neg (cuspRing.add qC qC)
    let sC : cuspRing.Carrier := cuspRing.add (cuspRing.mul qC qC) (cuspRing.neg c1sqT2)
    refine ⟨rC, sC, ?_⟩
    have hp_eq : pR = intPolyRing.add q c1T := by
      dsimp only [q]
      rw [intPolyRing.add_assoc, intPolyRing.add_left_neg, intPolyRing.add_zero]
    have hc1T_sq : intPolyRing.mul c1T c1T = cuspNorm.toFun c1sqT2 := by
      dsimp only [c1T, c1sqT2, cuspNorm]
      rw [intCast_mul]
      have hTT : intPolyRing.mul polyTR polyTR = polyT2R := rfl
      rw [← hTT]
      rw [intPolyRing.mul_assoc, ← intPolyRing.mul_assoc polyTR (intCast intPolyRing c1) polyTR,
          intPolyRing.mul_comm polyTR (intCast intPolyRing c1),
          intPolyRing.mul_assoc (intCast intPolyRing c1) polyTR polyTR,
          ← intPolyRing.mul_assoc]
    have hdiff : intPolyRing.add (intPolyRing.mul pR pR)
        (intPolyRing.mul (cuspNorm.toFun rC) pR) =
        intPolyRing.add (intPolyRing.mul c1T c1T) (intPolyRing.neg (intPolyRing.mul q q)) := by
      have hring_id : ∀ (u v : intPolyRing.Carrier),
          intPolyRing.add (intPolyRing.mul (intPolyRing.add u v) (intPolyRing.add u v))
            (intPolyRing.mul (intPolyRing.neg (intPolyRing.add u u)) (intPolyRing.add u v)) =
          intPolyRing.add (intPolyRing.mul v v) (intPolyRing.neg (intPolyRing.mul u u)) := by
        intro u v
        rw [ring_neg_mul]
        rw [ring_right_distrib intPolyRing u v (intPolyRing.add u v),
            intPolyRing.left_distrib u u v, intPolyRing.left_distrib v u v,
            intPolyRing.mul_comm v u]
        rw [ring_right_distrib intPolyRing u u (intPolyRing.add u v),
            intPolyRing.left_distrib u u v]
        rw [ring_neg_add, ring_neg_add]
        let A : intPolyRing.Carrier := intPolyRing.mul u u
        let B : intPolyRing.Carrier := intPolyRing.mul u v
        let C : intPolyRing.Carrier := intPolyRing.mul v v
        change intPolyRing.add
            (intPolyRing.add (intPolyRing.add A B) (intPolyRing.add B C))
            (intPolyRing.add (intPolyRing.add (intPolyRing.neg A) (intPolyRing.neg B))
                             (intPolyRing.add (intPolyRing.neg A) (intPolyRing.neg B))) =
          intPolyRing.add C (intPolyRing.neg A)
        rw [intPolyRing.add_assoc (intPolyRing.add A B) (intPolyRing.add B C)]
        rw [← intPolyRing.add_assoc (intPolyRing.add B C) (intPolyRing.add (intPolyRing.neg A) (intPolyRing.neg B))]
        rw [intPolyRing.add_comm (intPolyRing.add B C) (intPolyRing.add (intPolyRing.neg A) (intPolyRing.neg B))]
        rw [intPolyRing.add_assoc (intPolyRing.add (intPolyRing.neg A) (intPolyRing.neg B)) (intPolyRing.add B C)]
        rw [← intPolyRing.add_assoc (intPolyRing.add A B) (intPolyRing.add (intPolyRing.neg A) (intPolyRing.neg B))]
        have hAB : intPolyRing.add (intPolyRing.add A B)
            (intPolyRing.add (intPolyRing.neg A) (intPolyRing.neg B)) = intPolyRing.zero := by
          rw [← ring_neg_add, ring_add_right_neg]
        rw [hAB, intPolyRing.zero_add]
        rw [intPolyRing.add_comm B C, intPolyRing.add_assoc C B,
            intPolyRing.add_comm (intPolyRing.neg A) (intPolyRing.neg B),
            ← intPolyRing.add_assoc B (intPolyRing.neg B), ring_add_right_neg, intPolyRing.zero_add]
      have hr : cuspNorm.toFun rC = intPolyRing.neg (intPolyRing.add q q) := rfl
      rw [hr, hp_eq]
      exact hring_id q c1T
    change intPolyRing.add
        (intPolyRing.add (intPolyRing.mul pR pR) (intPolyRing.mul (cuspNorm.toFun rC) pR))
        (cuspNorm.toFun sC) = intPolyRing.zero
    rw [hdiff, hc1T_sq]
    have hs : cuspNorm.toFun sC =
        intPolyRing.add (intPolyRing.mul q q) (intPolyRing.neg (cuspNorm.toFun c1sqT2)) := rfl
    rw [hs]
    rw [intPolyRing.add_assoc (cuspNorm.toFun c1sqT2),
        ← intPolyRing.add_assoc (intPolyRing.neg (intPolyRing.mul q q)),
        intPolyRing.add_left_neg, intPolyRing.zero_add, ring_add_right_neg]

-- ============================================================================
-- Part 2: Universal bijection on F-points for every field F
-- ============================================================================

private def t2Cusp : cuspRing.Carrier := ⟨polyT2, rfl⟩
private def t3Cusp : cuspRing.Carrier := ⟨polyT3, rfl⟩

private def monomialList : Nat → List Int
  | 0 => [1]
  | k + 1 => 0 :: monomialList k

private theorem monomialList_norm (k : Nat) : stripZeros (monomialList k) = monomialList k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [monomialList, stripZeros]
    rw [ih]
    cases hm : monomialList k with
    | nil => cases k <;> cases hm
    | cons _ _ => rfl

private def monomialPoly (k : Nat) : intPolyRing.Carrier :=
  ⟨monomialList k, monomialList_norm k⟩

private theorem monomialPoly_coeff (k j : Nat) :
    polyCoeff (monomialPoly k).coeffs j = if j = k then 1 else 0 := by
  induction k generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ _ => rfl
  | succ k ih =>
    cases j with
    | zero => rfl
    | succ j' =>
      change polyCoeff (monomialPoly k).coeffs j' = if j' + 1 = k + 1 then 1 else 0
      rw [ih j']
      by_cases h : j' = k
      · subst h; simp only [↓reduceIte]
      · have h2 : j' + 1 ≠ k + 1 := by omega
        simp only [h, h2, ↓reduceIte]

private theorem monomialPoly_mul_t2 (k : Nat) :
    intPolyRing.mul polyT2R (monomialPoly k) = monomialPoly (k + 2) := by
  apply intPoly_ext
  intro j
  dsimp only [intPolyRing, polyT2R, polyT2]
  rw [stripZeros_coeff]
  dsimp only [listMul]
  rw [listAdd_coeff, listScale_coeff, Int.zero_mul, Int.zero_add]
  cases j with
  | zero => rfl
  | succ j1 =>
    dsimp only [polyCoeff]
    rw [listAdd_coeff, listScale_coeff, Int.zero_mul, Int.zero_add]
    cases j1 with
    | zero => rfl
    | succ j2 =>
      dsimp only [polyCoeff]
      rw [listAdd_coeff, listScale_coeff, Int.one_mul]
      have hnil : polyCoeff [0] j2 = 0 := by
        cases j2 <;> rfl
      rw [hnil, Int.add_zero]
      rw [monomialPoly_coeff k j2, monomialPoly_coeff (k + 2) (j2 + 2)]
      by_cases h : j2 = k
      · subst h; simp only [↓reduceIte]
      · have h2 : j2 + 2 ≠ k + 2 := by omega
        simp only [h, h2, ↓reduceIte]

private theorem list_split_last (l : List Int) (hne : l ≠ []) :
    ∃ (init : List Int) (last : Int), l = init ++ [last] ∧ init.length + 1 = l.length := by
  induction l with
  | nil => exact False.elim (hne rfl)
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨[], a, rfl, rfl⟩
    | cons b bs =>
      obtain ⟨init, last, heq, hlen⟩ := ih (by intro h; cases h)
      refine ⟨a :: init, last, ?_, ?_⟩
      · dsimp only [List.cons_append]; rw [heq]
      · change init.length + 1 + 1 = (b :: bs).length + 1; omega

private theorem cuspRing_hom_eq_of_t2_t3 {R : CommRing}
    (h1 h2 : RingHom cuspRing R)
    (ht2 : h1.toFun t2Cusp = h2.toFun t2Cusp)
    (ht3 : h1.toFun t3Cusp = h2.toFun t3Cusp) :
    ∀ x : cuspRing.Carrier, h1.toFun x = h2.toFun x := by
  have hmon : ∀ (k : Nat) (hk : k ≠ 1),
      h1.toFun (⟨monomialPoly k, by rw [monomialPoly_coeff]; simp only [hk.symm, ↓reduceIte]⟩ : cuspRing.Carrier) =
      h2.toFun (⟨monomialPoly k, by rw [monomialPoly_coeff]; simp only [hk.symm, ↓reduceIte]⟩ : cuspRing.Carrier) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      match k with
      | 0 =>
        have h10 : (⟨monomialPoly 0, by rw [monomialPoly_coeff]; rfl⟩ : cuspRing.Carrier) = cuspRing.one := rfl
        rw [h10, h1.map_one, h2.map_one]
      | 1 => exact False.elim (hk rfl)
      | 2 => exact ht2
      | 3 => exact ht3
      | m + 4 =>
        have hm2 : m + 2 ≠ 1 := by omega
        let mC : cuspRing.Carrier :=
          ⟨monomialPoly (m + 2), by rw [monomialPoly_coeff]; simp only [hm2.symm, ↓reduceIte]⟩
        have hmul : (⟨monomialPoly (m + 4), by rw [monomialPoly_coeff]; rfl⟩ : cuspRing.Carrier) =
            cuspRing.mul t2Cusp mC := by
          apply Subtype.ext
          exact (monomialPoly_mul_t2 (m + 2)).symm
        rw [hmul, h1.map_mul, h2.map_mul, ht2, ih (m + 2) (by omega) hm2]
  have hlen : ∀ (n : Nat) (l : List Int) (hlen_eq : l.length = n) (hl1 : polyCoeff l 1 = 0),
      h1.toFun (⟨mkPoly l, by dsimp only [mkPoly]; rw [stripZeros_coeff]; exact hl1⟩ : cuspRing.Carrier) =
      h2.toFun (⟨mkPoly l, by dsimp only [mkPoly]; rw [stripZeros_coeff]; exact hl1⟩ : cuspRing.Carrier) := by
    intro n
    induction n with
    | zero =>
      intro l hle hl1
      cases l with
      | nil =>
        have hz : (⟨mkPoly [], by dsimp only [mkPoly]; rw [stripZeros_coeff]; exact hl1⟩ : cuspRing.Carrier) = cuspRing.zero := rfl
        rw [hz, h1.map_zero, h2.map_zero]
      | cons _ _ => cases hle
    | succ n ih =>
      intro l hle hl1
      have hne : l ≠ [] := by intro h; subst h; cases hle
      obtain ⟨init, last, hl_eq, hinit_len_add⟩ := list_split_last l hne
      have hinit_len : init.length = n := by omega
      have hcoeff_app : ∀ (k : Nat),
          polyCoeff (init ++ [last]) k =
          if k < n then polyCoeff init k else if k = n then last else 0 := by
        intro k
        have haux : ∀ (xs : List Int) (j : Nat),
            polyCoeff (xs ++ [last]) j =
            if j < xs.length then polyCoeff xs j else if j = xs.length then last else 0 := by
          intro xs
          induction xs with
          | nil =>
            intro j
            cases j with
            | zero => rfl
            | succ _ => rfl
          | cons a as ihas =>
            intro j
            cases j with
            | zero => rfl
            | succ j' =>
              dsimp only [List.cons_append, polyCoeff, List.length_cons]
              rw [ihas j']
              by_cases hlt1 : j' < as.length
              · have hlt2 : j' + 1 < as.length + 1 := by omega
                simp only [hlt1, hlt2, ↓reduceIte]
              · have hlt2 : ¬ (j' + 1 < as.length + 1) := by omega
                by_cases heq1 : j' = as.length
                · subst heq1
                  simp only [Nat.lt_irrefl, ↓reduceIte]
                · have heq2 : j' + 1 ≠ as.length + 1 := by omega
                  simp only [hlt1, hlt2, heq1, heq2, ↓reduceIte]
        rw [haux init k, hinit_len]
      have hinit1 : polyCoeff init 1 = 0 := by
        have h1 := hl1
        rw [hl_eq, hcoeff_app 1] at h1
        by_cases hn : 1 < n
        · simp only [hn, ↓reduceIte] at h1; exact h1
        · cases init with
          | nil => rfl
          | cons _ as =>
            cases as with
            | nil => rfl
            | cons _ _ => dsimp only [List.length] at hinit_len; omega
      by_cases hn1 : n = 1
      · have hlast0 : last = 0 := by
          have h1 := hl1
          rw [hl_eq, hcoeff_app 1, hn1] at h1
          exact h1
        have hmk : mkPoly l = mkPoly init := by
          apply intPoly_ext
          intro k
          dsimp only [mkPoly]
          rw [stripZeros_coeff, stripZeros_coeff, hl_eq, hcoeff_app k, hlast0]
          by_cases hlt : k < n
          · simp only [hlt, ↓reduceIte]
          · simp only [hlt, ↓reduceIte]
            have hge : init.length ≤ k := by omega
            have hzero : ∀ (xs : List Int) (j : Nat), xs.length ≤ j → polyCoeff xs j = 0 := by
              intro xs
              induction xs with
              | nil => intro _ _; rfl
              | cons _ as iha =>
                intro j hj
                cases j with
                | zero => cases hj
                | succ j' => exact iha j' (by dsimp only [List.length] at hj; omega)
            rw [hzero init k hge]
            split <;> rfl
        have hsub : (⟨mkPoly l, by dsimp only [mkPoly]; rw [stripZeros_coeff]; exact hl1⟩ : cuspRing.Carrier) =
            ⟨mkPoly init, by dsimp only [mkPoly]; rw [stripZeros_coeff]; exact hinit1⟩ :=
          Subtype.ext hmk
        rw [hsub]
        exact ih init hinit_len hinit1
      · let monC : cuspRing.Carrier :=
          ⟨monomialPoly n, by rw [monomialPoly_coeff]; simp only [Ne.symm hn1, ↓reduceIte]⟩
        let initC : cuspRing.Carrier :=
          ⟨mkPoly init, by dsimp only [mkPoly]; rw [stripZeros_coeff]; exact hinit1⟩
        have hdecomp :
            (⟨mkPoly l, by dsimp only [mkPoly]; rw [stripZeros_coeff]; exact hl1⟩ : cuspRing.Carrier) =
            cuspRing.add initC (cuspRing.mul (intCast cuspRing last) monC) := by
          apply Subtype.ext
          apply intPoly_ext
          intro k
          have hcast : cuspNorm.toFun (intCast cuspRing last) = intCast intPolyRing last :=
            hom_intCast cuspNorm last
          change polyCoeff (mkPoly l).coeffs k =
            polyCoeff (intPolyRing.add (cuspNorm.toFun initC)
              (intPolyRing.mul (cuspNorm.toFun (intCast cuspRing last)) (cuspNorm.toFun monC))).coeffs k
          rw [hcast, intPoly_add_coeff, intPoly_intCast]
          dsimp only [initC, monC, cuspNorm]
          have hmul_c : polyCoeff (intPolyRing.mul (mkPoly [last]) (monomialPoly n)).coeffs k =
              if k = n then last else 0 := by
            dsimp only [intPolyRing, mkPoly]
            rw [stripZeros_coeff]
            cases h : stripZeros [last] with
            | nil =>
              have hl0 : last = 0 := by
                have := stripZeros_coeff [last] 0
                rw [h] at this
                exact this.symm
              rw [hl0]
              dsimp only [listMul, polyCoeff]
              split <;> rfl
            | cons a as =>
              have ha : a = last := by
                have := stripZeros_coeff [last] 0
                rw [h] at this
                exact this
              have has_nil : as = [] := by
                have hs : stripZeros [last] = if last = 0 then [] else [last] := rfl
                rw [hs] at h
                by_cases h0 : last = 0
                · simp only [h0, ↓reduceIte] at h; cases h
                · simp only [h0, ↓reduceIte] at h; cases h; rfl
              subst has_nil
              dsimp only [listMul]
              rw [listAdd_coeff, listScale_coeff, ha, monomialPoly_coeff]
              cases k with
              | zero =>
                dsimp only [polyCoeff]
                by_cases h0 : 0 = n <;> simp only [h0, ↓reduceIte] <;> omega
              | succ k' =>
                dsimp only [polyCoeff]
                by_cases h0 : k' + 1 = n <;> simp only [h0, ↓reduceIte] <;> omega
          rw [hmul_c]
          dsimp only [mkPoly]
          rw [stripZeros_coeff, stripZeros_coeff, hl_eq, hcoeff_app k]
          by_cases hlt : k < n
          · have hne_k : k ≠ n := by omega
            simp only [hlt, hne_k, ↓reduceIte]
            omega
          · simp only [hlt, ↓reduceIte]
            have hge : init.length ≤ k := by omega
            have hzero : ∀ (xs : List Int) (j : Nat), xs.length ≤ j → polyCoeff xs j = 0 := by
              intro xs
              induction xs with
              | nil => intro _ _; rfl
              | cons _ as iha =>
                intro j hj
                cases j with
                | zero => cases hj
                | succ j' => exact iha j' (by dsimp only [List.length] at hj; omega)
            rw [hzero init k hge, Int.zero_add]
        rw [hdecomp, h1.map_add, h2.map_add, h1.map_mul, h2.map_mul,
            hom_intCast h1, hom_intCast h2, ih init hinit_len hinit1, hmon n hn1]
  intro x
  cases x with
  | mk p hp =>
    cases p with
    | mk cs hc =>
      have hx : (⟨⟨cs, hc⟩, hp⟩ : cuspRing.Carrier) =
          ⟨mkPoly cs, by dsimp only [mkPoly]; rw [stripZeros_coeff]; exact hp⟩ := by
        apply Subtype.ext
        dsimp only [mkPoly]
        congr 1
        exact hc.symm
      rw [hx]
      exact hlen cs.length cs rfl hp

private def compHom {R S T : CommRing} (g : RingHom S T) (f : RingHom R S) : RingHom R T where
  toFun := fun x => g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_one := by rw [f.map_one, g.map_one]
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_mul := fun x y => by rw [f.map_mul, g.map_mul]
  map_neg := fun x => by rw [f.map_neg, g.map_neg]

private theorem part2_bijection_on_field_points :
    ∀ (F : FieldStruct) (phi : RingHom cuspRing F.toCommRing),
      (∃ psi : RingHom intPolyRing F.toCommRing,
        ∀ x : cuspRing.Carrier, psi.toFun (cuspNorm.toFun x) = phi.toFun x) ∧
      (∀ psi1 psi2 : RingHom intPolyRing F.toCommRing,
        (∀ x : cuspRing.Carrier, psi1.toFun (cuspNorm.toFun x) = phi.toFun x) →
        (∀ x : cuspRing.Carrier, psi2.toFun (cuspNorm.toFun x) = phi.toFun x) →
        ∀ p : IntPoly, psi1.toFun p = psi2.toFun p) := by
  intro F phi
  let a : F.Carrier := phi.toFun t2Cusp
  let b : F.Carrier := phi.toFun t3Cusp
  have hab : F.mul (F.mul a a) a = F.mul b b := by
    have h6 : cuspRing.mul (cuspRing.mul t2Cusp t2Cusp) t2Cusp = cuspRing.mul t3Cusp t3Cusp := rfl
    have hphi := congrArg phi.toFun h6
    rw [phi.map_mul, phi.map_mul, phi.map_mul] at hphi
    exact hphi
  refine ⟨?_, ?_⟩
  · -- Existence
    let c : F.Carrier :=
      match F.decZero a with
      | isTrue _ => F.zero
      | isFalse _ => F.mul b (F.inv a)
    have hc2 : F.mul c c = a := by
      dsimp only [c]
      cases F.decZero a with
      | isTrue ha0 =>
        dsimp only []
        rw [ha0, ring_mul_zero F.toCommRing]
      | isFalse ha_ne =>
        dsimp only []
        rw [F.mul_assoc b (F.inv a), ← F.mul_assoc (F.inv a) b, F.mul_comm (F.inv a) b,
            F.mul_assoc b (F.inv a), ← F.mul_assoc b b, ← hab]
        rw [F.mul_assoc (F.mul a a) a, ← F.mul_assoc a (F.inv a), F.mul_inv_cancel a ha_ne,
            F.one_mul, F.mul_assoc a a (F.inv a), F.mul_inv_cancel a ha_ne, F.mul_one]
    have hc3 : F.mul (F.mul c c) c = b := by
      rw [hc2]
      dsimp only [c]
      cases F.decZero a with
      | isTrue ha0 =>
        dsimp only []
        rw [ha0, ring_mul_zero F.toCommRing]
        have hb2 : F.mul b b = F.zero := by
          rw [← hab, ha0, ring_mul_zero F.toCommRing]
        cases F.decZero b with
        | isTrue hb0 => exact hb0.symm
        | isFalse hb_ne => exact (field_mul_eq_zero F b b hb2 hb_ne).symm
      | isFalse ha_ne =>
        dsimp only []
        rw [F.mul_comm b (F.inv a), ← F.mul_assoc a (F.inv a) b, F.mul_inv_cancel a ha_ne, F.one_mul]
    let psi := evalHom F.toCommRing c
    refine ⟨psi, ?_⟩
    have hpsi_t2 : (compHom psi cuspNorm).toFun t2Cusp = phi.toFun t2Cusp := by
      dsimp only [compHom, psi, evalHom, cuspNorm, t2Cusp, polyT2, listEval]
      change F.add F.zero (F.mul c (F.add F.zero (F.mul c (F.add (F.add F.zero F.one) (F.mul c F.zero))))) = a
      rw [ring_mul_zero F.toCommRing, F.add_zero, F.zero_add, F.zero_add, F.zero_add, F.mul_one]
      exact hc2
    have hpsi_t3 : (compHom psi cuspNorm).toFun t3Cusp = phi.toFun t3Cusp := by
      dsimp only [compHom, psi, evalHom, cuspNorm, t3Cusp, polyT3, listEval]
      change F.add F.zero (F.mul c (F.add F.zero (F.mul c (F.add F.zero (F.mul c (F.add (F.add F.zero F.one) (F.mul c F.zero))))))) = b
      rw [ring_mul_zero F.toCommRing, F.add_zero, F.zero_add, F.zero_add, F.zero_add, F.zero_add, F.mul_one]
      rw [← F.mul_assoc]
      exact hc3
    exact cuspRing_hom_eq_of_t2_t3 (compHom psi cuspNorm) phi hpsi_t2 hpsi_t3
  · -- Uniqueness
    intro psi1 psi2 h1 h2 p
    have ht1_sq : F.mul (psi1.toFun polyTR) (psi1.toFun polyTR) = a := by
      rw [← psi1.map_mul]
      exact h1 t2Cusp
    have ht2_sq : F.mul (psi2.toFun polyTR) (psi2.toFun polyTR) = a := by
      rw [← psi2.map_mul]
      exact h2 t2Cusp
    have ht1_cu : F.mul (psi1.toFun polyTR) a = b := by
      rw [← ht1_sq, ← psi1.map_mul, ← psi1.map_mul]
      have hmul : intPolyRing.mul polyTR (intPolyRing.mul polyTR polyTR) = cuspNorm.toFun t3Cusp := rfl
      rw [hmul]
      exact h1 t3Cusp
    have ht2_cu : F.mul (psi2.toFun polyTR) a = b := by
      rw [← ht2_sq, ← psi2.map_mul, ← psi2.map_mul]
      have hmul : intPolyRing.mul polyTR (intPolyRing.mul polyTR polyTR) = cuspNorm.toFun t3Cusp := rfl
      rw [hmul]
      exact h2 t3Cusp
    have ht_eq : psi1.toFun polyTR = psi2.toFun polyTR := by
      cases F.decZero a with
      | isTrue ha0 =>
        rw [ha0] at ht1_sq ht2_sq
        have h1z : psi1.toFun polyTR = F.zero := by
          cases F.decZero (psi1.toFun polyTR) with
          | isTrue hz => exact hz
          | isFalse hne => exact field_mul_eq_zero F _ _ ht1_sq hne
        have h2z : psi2.toFun polyTR = F.zero := by
          cases F.decZero (psi2.toFun polyTR) with
          | isTrue hz => exact hz
          | isFalse hne => exact field_mul_eq_zero F _ _ ht2_sq hne
        rw [h1z, h2z]
      | isFalse ha_ne =>
        have h12 : F.mul (psi1.toFun polyTR) a = F.mul (psi2.toFun polyTR) a := by
          rw [ht1_cu, ht2_cu]
        have hinv := congrArg (fun z => F.mul z (F.inv a)) h12
        rw [F.mul_assoc, F.mul_assoc, F.mul_inv_cancel a ha_ne, F.mul_one, F.mul_one] at hinv
        exact hinv
    exact (hom_eq_evalHom psi1 p).trans (by rw [ht_eq]; exact (hom_eq_evalHom psi2 p).symm)

-- ============================================================================
-- Part 3: Obstruction (no retraction & no inverse on Z-points)
-- ============================================================================

private theorem listEvalZ_stripZeros (c : Int) (l : List Int) :
    listEvalZ c (stripZeros l) = listEvalZ c l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    dsimp only [stripZeros]
    cases h : stripZeros rest with
    | nil =>
      rw [h] at ih
      dsimp only [listEvalZ] at ih
      by_cases ha : a = 0
      · simp only [ha, ↓reduceIte, listEvalZ]
        rw [← ih]
        omega
      · simp only [ha, ↓reduceIte, listEvalZ]
        rw [← ih]
    | cons b bs =>
      rw [h] at ih
      change a + c * listEvalZ c (b :: bs) = a + c * listEvalZ c rest
      rw [ih]

private theorem listEvalZ_add (c : Int) (xs ys : List Int) :
    listEvalZ c (listAdd xs ys) = listEvalZ c xs + listEvalZ c ys := by
  induction xs generalizing ys with
  | nil => dsimp only [listAdd, listEvalZ]; omega
  | cons x xs ih =>
    cases ys with
    | nil => dsimp only [listAdd, listEvalZ]; omega
    | cons y ys =>
      dsimp only [listAdd, listEvalZ]
      rw [ih ys, Int.mul_add]
      omega

private theorem listEvalZ_neg (c : Int) (xs : List Int) :
    listEvalZ c (listNeg xs) = -(listEvalZ c xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [listNeg, listEvalZ]
    rw [ih, Int.mul_neg]
    omega

private def listAbsSum : List Int → Nat
  | [] => 0
  | a :: rest => a.natAbs + listAbsSum rest

private theorem cauchy_eval_ne_zero (l : List Int) (hnorm : stripZeros l = l) (hne : l ≠ [])
    (c : Int) (hc : (1 + listAbsSum l : Nat) ≤ c) :
    1 ≤ (listEvalZ c l).natAbs := by
  induction l with
  | nil => exact False.elim (hne rfl)
  | cons a rest ih =>
    cases rest with
    | nil =>
      have ha : a ≠ 0 := by
        intro h0
        subst h0
        dsimp only [stripZeros] at hnorm
        cases hnorm
      dsimp only [listEvalZ]
      rw [Int.mul_zero, Int.add_zero]
      omega
    | cons b bs =>
      have hrest_norm : stripZeros (b :: bs) = b :: bs := by
        have hstep : (match stripZeros (b :: bs) with | [] => if a = 0 then [] else [a] | r => a :: r) = a :: b :: bs :=
          hnorm
        cases hsr : stripZeros (b :: bs) with
        | nil =>
          rw [hsr] at hstep
          by_cases ha : a = 0
          · simp only [ha, ↓reduceIte] at hstep; cases hstep
          · simp only [ha, ↓reduceIte] at hstep; cases hstep
        | cons u us =>
          rw [hsr] at hstep
          cases hstep
          rfl
      have hrest_c : ((1 + listAbsSum (b :: bs) : Nat) : Int) ≤ c := by
        have hsum : listAbsSum (a :: b :: bs) = a.natAbs + listAbsSum (b :: bs) := rfl
        rw [hsum] at hc
        omega
      have hval : 1 ≤ (listEvalZ c (b :: bs)).natAbs :=
        ih hrest_norm (by intro h; cases h) hrest_c
      have hsum : listAbsSum (a :: b :: bs) = a.natAbs + listAbsSum (b :: bs) := rfl
      rw [hsum] at hc
      let v : Int := listEvalZ c (b :: bs)
      have hv : 1 ≤ v.natAbs := hval
      change 1 ≤ (a + c * v).natAbs
      have ha_le : (a.natAbs : Int) + 1 ≤ c := by omega
      have hcv_ge : c ≤ ((c * v).natAbs : Int) := by
        by_cases hvpos : 0 ≤ v
        · have hv1 : 1 ≤ v := by omega
          have hmul : c * 1 ≤ c * v := Int.mul_le_mul_of_nonneg_left hv1 (by omega)
          omega
        · have hv1 : 1 ≤ -v := by omega
          have hmul : c * 1 ≤ c * (-v) := Int.mul_le_mul_of_nonneg_left hv1 (by omega)
          rw [Int.mul_neg] at hmul
          omega
      omega

private theorem part3_obstruction :
    (∀ rho : RingHom intPolyRing cuspRing,
      ¬ (∀ x : cuspRing.Carrier, rho.toFun (cuspNorm.toFun x) = x)) ∧
    (∀ beta : RingHom intPolyRing cuspRing,
      ¬ (∀ c : Int, polyEvalZ (cuspNorm.toFun (beta.toFun polyT)) c = c)) := by
  refine ⟨?_, ?_⟩
  · -- (a) No retraction
    intro rho hret
    let q : intPolyRing.Carrier := (rho.toFun polyTR).1
    have hq1 : polyCoeff q.coeffs 1 = 0 := (rho.toFun polyTR).2
    have hqq : intPolyRing.mul q q = polyT2R := by
      have h1 : cuspRing.mul (rho.toFun polyTR) (rho.toFun polyTR) = t2Cusp := by
        rw [← rho.map_mul]
        exact hret t2Cusp
      exact congrArg Subtype.val h1
    have hcoeff0 : polyCoeff (intPolyRing.mul q q).coeffs 0 =
        polyCoeff q.coeffs 0 * polyCoeff q.coeffs 0 := by
      dsimp only [intPolyRing]
      rw [stripZeros_coeff]
      cases hqc : q.coeffs with
      | nil => rfl
      | cons c0 cs =>
        dsimp only [listMul]
        rw [listAdd_coeff, listScale_coeff]
        dsimp only [polyCoeff]
        omega
    have hc0_sq : polyCoeff q.coeffs 0 * polyCoeff q.coeffs 0 = 0 := by
      rw [← hcoeff0, hqq]
      rfl
    have hc0 : polyCoeff q.coeffs 0 = 0 := by
      by_cases h : polyCoeff q.coeffs 0 = 0
      · exact h
      · have hpos : 0 < polyCoeff q.coeffs 0 * polyCoeff q.coeffs 0 := by
          by_cases hlt : 0 < polyCoeff q.coeffs 0
          · exact Int.mul_pos hlt hlt
          · have hneg : polyCoeff q.coeffs 0 < 0 := by omega
            exact Int.mul_pos_of_neg_of_neg hneg hneg
        omega
    have hcoeff2 : polyCoeff (intPolyRing.mul q q).coeffs 2 = 0 := by
      dsimp only [intPolyRing]
      rw [stripZeros_coeff]
      cases hqc : q.coeffs with
      | nil => rfl
      | cons c0 cs =>
        have hc0' : c0 = 0 := by rw [hqc] at hc0; exact hc0
        dsimp only [listMul]
        rw [listAdd_coeff, listScale_coeff, hc0', Int.zero_mul, Int.zero_add]
        dsimp only [polyCoeff]
        cases cs with
        | nil => rfl
        | cons c1 cs' =>
          have hc1' : c1 = 0 := by rw [hqc] at hq1; exact hq1
          dsimp only [listMul]
          rw [listAdd_coeff, listScale_coeff, hc1', Int.zero_mul, Int.zero_add]
          dsimp only [polyCoeff]
          cases cs' with
          | nil => rfl
          | cons c2 cs'' =>
            dsimp only [listMul]
            rw [listAdd_coeff, listScale_coeff]
            dsimp only [polyCoeff]
            rw [Int.mul_zero]
            rfl
    have h1 : (0 : Int) = 1 := by
      rw [← hcoeff2, hqq]
      rfl
    omega
  · -- (b) No inverse on Z-points
    intro beta hinv
    let q : intPolyRing.Carrier := cuspNorm.toFun (beta.toFun polyTR)
    have hq1 : polyCoeff q.coeffs 1 = 0 := (beta.toFun polyTR).2
    let r : intPolyRing.Carrier := intPolyRing.add q (intPolyRing.neg polyTR)
    have hr1 : polyCoeff r.coeffs 1 = -1 := by
      dsimp only [r]
      rw [intPoly_add_coeff, intPoly_neg_coeff, hq1]
      dsimp only [polyTR, polyT, polyCoeff]
      omega
    have hr_ne : r.coeffs ≠ [] := by
      intro hnil
      rw [hnil] at hr1
      dsimp only [polyCoeff] at hr1
      omega
    let c : Int := ((1 + listAbsSum r.coeffs : Nat) : Int)
    have hnz : 1 ≤ (polyEvalZ r c).natAbs :=
      cauchy_eval_ne_zero r.coeffs r.isNorm hr_ne c (by omega)
    have hz : polyEvalZ r c = 0 := by
      dsimp only [polyEvalZ, r, intPolyRing]
      rw [listEvalZ_stripZeros, listEvalZ_add, listEvalZ_stripZeros, listEvalZ_neg]
      have hq_eval : listEvalZ c q.coeffs = c := hinv c
      have ht_eval : listEvalZ c polyTR.coeffs = c := by
        dsimp only [polyTR, polyT, listEvalZ]
        omega
      rw [hq_eval, ht_eval]
      omega
    rw [hz] at hnz
    cases hnz

-- ============================================================================
-- Part 4: Exact factorization / obstruction criterion through normalization
-- ============================================================================

private theorem part4_factorization_criterion :
    ∀ (R : CommRing) (f_tilde : RingHom R intPolyRing),
      ((∃ f : RingHom R cuspRing,
         ∀ r : R.Carrier, cuspNorm.toFun (f.toFun r) = f_tilde.toFun r) ↔
       (∀ r : R.Carrier, polyCoeff (f_tilde.toFun r).coeffs 1 = 0)) ∧
      (∀ f1 f2 : RingHom R cuspRing,
        (∀ r : R.Carrier, cuspNorm.toFun (f1.toFun r) = f_tilde.toFun r) →
        (∀ r : R.Carrier, cuspNorm.toFun (f2.toFun r) = f_tilde.toFun r) →
        ∀ r : R.Carrier, f1.toFun r = f2.toFun r) := by
  intro R f_tilde
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro ⟨f, hf⟩ r
    rw [← hf r]
    exact (f.toFun r).2
  · intro h1
    refine ⟨{
      toFun := fun r => ⟨f_tilde.toFun r, h1 r⟩
      map_zero := Subtype.ext f_tilde.map_zero
      map_one := Subtype.ext f_tilde.map_one
      map_add := fun x y => Subtype.ext (f_tilde.map_add x y)
      map_mul := fun x y => Subtype.ext (f_tilde.map_mul x y)
      map_neg := fun x => Subtype.ext (f_tilde.map_neg x)
    }, fun _ => rfl⟩
  · intro f1 f2 h1 h2 r
    apply Subtype.ext
    change cuspNorm.toFun (f1.toFun r) = cuspNorm.toFun (f2.toFun r)
    rw [h1 r, h2 r]

end OMA.P_mo_52352

theorem OMA.solution : type_of% @OMA.S_mo_52352.main :=
  ⟨OMA.P_mo_52352.part1_non_normal_and_integral,
   OMA.P_mo_52352.part2_bijection_on_field_points,
   OMA.P_mo_52352.part3_obstruction,
   OMA.P_mo_52352.part4_factorization_criterion⟩
