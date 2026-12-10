import OMAStatements.S_mo_119273

namespace OMA.P_mo_119273

open OMA.S_mo_119273

/-!
# Proof for MO-119273: Real Schubert Calculus and Even-Even Partitions
-/

-- ============================================================================
-- Section 1: General Even-Even Giambelli Squaring Theorem
-- ============================================================================

private def parityEquiv (k : Nat) : Fin k ⊕ Fin k ≃ Fin (2 * k) where
  toFun
    | Sum.inl i => ⟨2 * i.val, by omega⟩
    | Sum.inr i => ⟨2 * i.val + 1, by omega⟩
  invFun r :=
    if r.val % 2 = 0 then
      Sum.inl ⟨r.val / 2, by omega⟩
    else
      Sum.inr ⟨r.val / 2, by omega⟩
  left_inv x := by
    cases x with
    | inl i =>
      have hmod : (2 * i.val) % 2 = 0 := by omega
      simp only [hmod, ↓reduceIte, Sum.inl.injEq]
      apply Fin.ext
      dsimp only
      omega
    | inr i =>
      have hmod : (2 * i.val + 1) % 2 ≠ 0 := by omega
      simp only [hmod, ↓reduceIte, Sum.inr.injEq]
      apply Fin.ext
      dsimp only
      omega
  right_inv r := by
    by_cases hmod : r.val % 2 = 0
    · simp only [hmod, ↓reduceIte]
      apply Fin.ext
      dsimp only
      omega
    · simp only [hmod, ↓reduceIte]
      apply Fin.ext
      dsimp only
      omega

private theorem part1_even_even_sq (R : Type) [CommRing R] (k : Nat)
    (a : Fin k → Int) (w : Int → R) (hodd : ∀ m : Int, w (2 * m + 1) = 0) :
    schurDet w (doubleEvenPartition a) = (schurDet (fun m => w (2 * m)) a) ^ 2 := by
  let A : Matrix (Fin k) (Fin k) R := giambelliMatrix (fun m => w (2 * m)) a
  let M : Matrix (Fin (2 * k)) (Fin (2 * k)) R := giambelliMatrix w (doubleEvenPartition a)
  have hreidx : (Matrix.reindex (parityEquiv k).symm (parityEquiv k).symm M).det = M.det :=
    Matrix.det_reindex_self (parityEquiv k).symm M
  have hblocks :
      Matrix.reindex (parityEquiv k).symm (parityEquiv k).symm M = Matrix.fromBlocks A 0 0 A := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          Matrix.fromBlocks_apply₁₁, M, A, giambelliMatrix, doubleEvenPartition, parityEquiv,
          Equiv.coe_fn_mk]
        have hdiv : (2 * i.val) / 2 = i.val := by omega
        have hfin : (⟨(2 * i.val) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin k) = i :=
          Fin.ext hdiv
        rw [hfin]
        congr 1
        omega
      | inr j =>
        simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, M, giambelliMatrix, doubleEvenPartition,
          parityEquiv, Equiv.coe_fn_mk]
        have hdiv : (2 * i.val) / 2 = i.val := by omega
        have hfin : (⟨(2 * i.val) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin k) = i :=
          Fin.ext hdiv
        rw [hfin]
        have hidx : 2 * a i - ((2 * i.val : Nat) : Int) + ((2 * j.val + 1 : Nat) : Int) =
            2 * (a i - (i.val : Int) + (j.val : Int)) + 1 := by omega
        rw [hidx]
        exact hodd _
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, M, giambelliMatrix, doubleEvenPartition,
          parityEquiv, Equiv.coe_fn_mk]
        have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
        have hfin : (⟨(2 * i.val + 1) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin k) = i :=
          Fin.ext hdiv
        rw [hfin]
        have hidx : 2 * a i - ((2 * i.val + 1 : Nat) : Int) + ((2 * j.val : Nat) : Int) =
            2 * (a i - (i.val : Int) + (j.val : Int) - 1) + 1 := by omega
        rw [hidx]
        exact hodd _
      | inr j =>
        simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          Matrix.fromBlocks_apply₂₂, M, A, giambelliMatrix, doubleEvenPartition, parityEquiv,
          Equiv.coe_fn_mk]
        have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
        have hfin : (⟨(2 * i.val + 1) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin k) = i :=
          Fin.ext hdiv
        rw [hfin]
        congr 1
        omega
  calc
    schurDet w (doubleEvenPartition a) = M.det := rfl
    _ = (Matrix.reindex (parityEquiv k).symm (parityEquiv k).symm M).det := hreidx.symm
    _ = (Matrix.fromBlocks A 0 0 A).det := by rw [hblocks]
    _ = A.det * A.det := Matrix.det_fromBlocks_zero₁₂ A 0 A
    _ = A.det ^ 2 := (pow_two A.det).symm

-- ============================================================================
-- Section 2: Characteristic-2 Frobenius & Mod-2 Pontryagin Identification
-- ============================================================================

private def frobHom {R : Type*} [CommRing R] (hchar2 : ∀ x : R, x + x = 0) : R →+* R where
  toFun x := x ^ 2
  map_one' := one_pow 2
  map_mul' x y := mul_pow x y 2
  map_zero' := zero_pow (by decide : 2 ≠ 0)
  map_add' x y := by
    calc
      (x + y) ^ 2 = x ^ 2 + (x * y + x * y) + y ^ 2 := by ring
      _ = x ^ 2 + 0 + y ^ 2 := by rw [hchar2 (x * y)]
      _ = x ^ 2 + y ^ 2 := by rw [add_zero]

private theorem part2_char2_pontryagin (R : Type) [CommRing R] (k : Nat)
    (a : Fin k → Int) (w : Int → R)
    (hchar2 : ∀ x : R, x + x = 0)
    (hodd : ∀ m : Int, w (2 * m + 1) = 0) :
    schurDet w (doubleEvenPartition a) = schurDet (fun m => (w (2 * m)) ^ 2) a := by
  rw [part1_even_even_sq R k a w hodd]
  have hdet := RingHom.map_det (frobHom hchar2) (giambelliMatrix (fun m => w (2 * m)) a)
  exact hdet

-- ============================================================================
-- Section 3: Whitney-Sum Compatibility under Mod-2 Reduction
-- ============================================================================

private lemma sum_range_two_mul_add_one {R : Type*} [CommRing R] (f : Nat → R)
    (hodd : ∀ r : Nat, f (2 * r + 1) = 0) :
    ∀ d : Nat, (Finset.range (2 * d + 1)).sum f = (Finset.range (d + 1)).sum (fun r => f (2 * r)) := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : 2 * (d + 1) + 1 = (2 * d + 1) + 1 + 1 := by omega
    have h2 : 2 * d + 1 + 1 = 2 * (d + 1) := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih, hodd d, add_zero, h2,
      ← Finset.sum_range_succ (fun r => f (2 * r)) (d + 1)]

private theorem part3_whitney_mod2 (R : Type) [CommRing R] (k m : Nat)
    (W : WhitneySystem R (2 * k) (2 * m))
    (hchar2 : ∀ x : R, x + x = 0)
    (hodd : ∀ j : Int, W.c (2 * j + 1) = 0 ∧ W.cPerp (2 * j + 1) = 0) :
    IsWhitneyPair R k m (fun j => (W.c (2 * j)) ^ 2) (fun j => (W.cPerp (2 * j)) ^ 2) := by
  rcases W.valid with ⟨hc0, hq0, hneg, hkc, hmq, hwhit⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hc0]
  · simp [hq0]
  · intro j hj
    have ⟨hc, hq⟩ := hneg (2 * j) (by omega)
    exact ⟨by simp [hc], by simp [hq]⟩
  · intro j hj
    have hc := hkc (2 * j) (by omega)
    simp [hc]
  · intro j hj
    have hq := hmq (2 * j) (by omega)
    simp [hq]
  · intro d hd
    have hsum_even :
        (Finset.range (d + 1)).sum
            (fun r => (W.c (2 * (r : Int))) ^ 2 * (W.cPerp (2 * ((d - r : Nat) : Int))) ^ 2) =
        frobHom hchar2
          ((Finset.range (d + 1)).sum
            (fun r => W.c (2 * (r : Int)) * W.cPerp (2 * ((d - r : Nat) : Int)))) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      exact (map_mul (frobHom hchar2) _ _).symm
    rw [hsum_even]
    let f : Nat → R := fun u => W.c (u : Int) * W.cPerp ((2 * d - u : Nat) : Int)
    have hfodd : ∀ r : Nat, f (2 * r + 1) = 0 := by
      intro r
      dsimp only [f]
      have hcast : ((2 * r + 1 : Nat) : Int) = 2 * (r : Int) + 1 := by omega
      rw [hcast, (hodd (r : Int)).1, zero_mul]
    have hlink :
        (Finset.range (d + 1)).sum
            (fun r => W.c (2 * (r : Int)) * W.cPerp (2 * ((d - r : Nat) : Int))) =
        (Finset.range (2 * d + 1)).sum f := by
      rw [sum_range_two_mul_add_one f hfodd d]
      refine Finset.sum_congr rfl fun r hr => ?_
      dsimp only [f]
      have hle : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hc1 : (2 * (r : Int)) = ((2 * r : Nat) : Int) := by omega
      have hc2 : 2 * ((d - r : Nat) : Int) = ((2 * d - 2 * r : Nat) : Int) := by omega
      rw [hc1, hc2]
    rw [hlink, hwhit (2 * d) (by omega), map_zero]

-- ============================================================================
-- Section 4: Exact Single-Row Giambelli Defect & Char-2 Counterexample
-- ============================================================================

private theorem part4_single_row_giambelli (R : Type) [CommRing R] (w : Int → R) (i : Int) :
    schurDet w (doubleEvenPartition (fun _ : Fin 1 => i)) =
      w (2 * i) ^ 2 - w (2 * i - 1) * w (2 * i + 1) := by
  dsimp only [schurDet]
  rw [Matrix.det_fin_two]
  simp only [giambelliMatrix, doubleEvenPartition, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
  have h00 : 2 * i - (0 : Int) + (0 : Int) = 2 * i := by omega
  have h11 : 2 * i - (1 : Int) + (1 : Int) = 2 * i := by omega
  have h01 : 2 * i - (0 : Int) + (1 : Int) = 2 * i + 1 := by omega
  have h10 : 2 * i - (1 : Int) + (0 : Int) = 2 * i - 1 := by omega
  rw [h00, h11, h01, h10, pow_two, mul_comm (w (2 * i + 1)) (w (2 * i - 1))]

private inductive F2 : Type where
  | zero : F2
  | one : F2
  deriving DecidableEq

private def F2.add : F2 → F2 → F2
  | F2.zero, y => y
  | x, F2.zero => x
  | F2.one, F2.one => F2.zero

private def F2.mul : F2 → F2 → F2
  | F2.one, F2.one => F2.one
  | _, _ => F2.zero

private instance : Zero F2 := ⟨F2.zero⟩
private instance : One F2 := ⟨F2.one⟩
private instance : Add F2 := ⟨F2.add⟩
private instance : Neg F2 := ⟨id⟩
private instance : Mul F2 := ⟨F2.mul⟩

private instance : CommRing F2 where
  zero := F2.zero
  one := F2.one
  add := F2.add
  neg := id
  sub := F2.add
  mul := F2.mul
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  npow := npowRec
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  neg_add_cancel a := by cases a <;> rfl
  sub_eq_add_neg a b := by cases a <;> cases b <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl

private theorem part5_odd_class_counterexample :
    ∃ (R : Type) (_ : CommRing R) (w : Int → R),
      (∀ x : R, x + x = 0) ∧
      schurDet w (doubleEvenPartition (fun _ : Fin 1 => (1 : Int))) ≠
        schurDet (fun m => (w (2 * m)) ^ 2) (fun _ : Fin 1 => (1 : Int)) := by
  let w : Int → F2 := fun n => if n = 1 ∨ n = 3 then F2.one else F2.zero
  refine ⟨F2, inferInstance, w, ?_, ?_⟩
  · intro x
    cases x <;> rfl
  · rw [part4_single_row_giambelli F2 w 1]
    have hrhs : schurDet (fun m => (w (2 * m)) ^ 2) (fun _ : Fin 1 => (1 : Int)) = (w 2) ^ 2 := by
      dsimp only [schurDet]
      rw [Matrix.det_fin_one]
      simp [giambelliMatrix]
    rw [hrhs]
    have hw2 : w 2 = F2.zero := rfl
    have hw1 : w 1 = F2.one := rfl
    have hw3 : w 3 = F2.one := rfl
    have h21 : (2 : Int) * 1 = 2 := rfl
    have h21m : (2 : Int) - 1 = 1 := rfl
    have h21p : (2 : Int) + 1 = 3 := rfl
    rw [h21, h21m, h21p, hw2, hw1, hw3]
    decide

-- ============================================================================
-- Section 5: Universal Gr_2(4, C) <-> Gr_4(8, R) Identity & Integral Witness
-- ============================================================================

private theorem part6_gr24_universal (R : Type) [CommRing R] (W : WhitneySystem R 2 2) :
    schurDet W.cPerp (fun _ : Fin 1 => (1 : Int)) ^ 4 =
      2 * schurDet W.cPerp (fun _ : Fin 2 => (2 : Int)) := by
  rcases W.valid with ⟨hc0, hq0, _, hkc, hmq, hwhit⟩
  have hc3 : W.c 3 = 0 := hkc 3 (by omega)
  have hc4 : W.c 4 = 0 := hkc 4 (by omega)
  have hq3 : W.cPerp 3 = 0 := hmq 3 (by omega)
  have hq4 : W.cPerp 4 = 0 := hmq 4 (by omega)
  have hd1 := hwhit 1 (by omega)
  have hd2 := hwhit 2 (by omega)
  have hd3 := hwhit 3 (by omega)
  have hd4 := hwhit 4 (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hd1 hd2 hd3 hd4
  norm_num [hc0, hq0, hc3, hc4, hq3, hq4] at hd1 hd2 hd3 hd4
  have hc1 : W.c 1 = -W.cPerp 1 := eq_neg_of_add_eq_zero_right hd1
  have hc2 : W.c 2 = W.cPerp 1 * W.cPerp 1 - W.cPerp 2 := by
    rw [hc1, neg_mul] at hd2
    have hsub := eq_neg_of_add_eq_zero_right hd2
    rw [neg_add, neg_neg, add_comm] at hsub
    simpa [sub_eq_add_neg] using hsub
  have hq1_cube : W.cPerp 1 ^ 3 = 2 * W.cPerp 1 * W.cPerp 2 := by
    rw [hc1, hc2, neg_mul, sub_mul] at hd3
    have h1 : W.cPerp 1 * W.cPerp 1 * W.cPerp 1 = W.cPerp 1 * W.cPerp 2 + W.cPerp 2 * W.cPerp 1 := by
      apply sub_eq_zero.mp
      calc
        W.cPerp 1 * W.cPerp 1 * W.cPerp 1 - (W.cPerp 1 * W.cPerp 2 + W.cPerp 2 * W.cPerp 1)
            = -(W.cPerp 1 * W.cPerp 2) + (W.cPerp 1 * W.cPerp 1 * W.cPerp 1 - W.cPerp 2 * W.cPerp 1) := by
              ring
        _ = 0 := hd3
    calc
      W.cPerp 1 ^ 3 = W.cPerp 1 * W.cPerp 1 * W.cPerp 1 := by
        rw [pow_succ, pow_two]
      _ = W.cPerp 1 * W.cPerp 2 + W.cPerp 1 * W.cPerp 2 := by
        rw [h1, mul_comm (W.cPerp 2) (W.cPerp 1)]
      _ = 2 * W.cPerp 1 * W.cPerp 2 := by
        rw [two_mul, add_mul]
  have hq2_sq : W.cPerp 1 ^ 2 * W.cPerp 2 = W.cPerp 2 ^ 2 := by
    rw [hc2, sub_mul] at hd4
    have h1 := sub_eq_zero.mp hd4
    simpa [pow_two] using h1
  have hlhs : schurDet W.cPerp (fun _ : Fin 1 => (1 : Int)) = W.cPerp 1 := by
    dsimp only [schurDet]
    rw [Matrix.det_fin_one]
    simp [giambelliMatrix]
  have hrhs : schurDet W.cPerp (fun _ : Fin 2 => (2 : Int)) = W.cPerp 2 ^ 2 := by
    dsimp only [schurDet]
    rw [Matrix.det_fin_two]
    simp only [giambelliMatrix, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
    have h20 : (2 : Int) - (0 : Int) + (0 : Int) = 2 := rfl
    have h21 : (2 : Int) - (1 : Int) + (1 : Int) = 2 := rfl
    have h201 : (2 : Int) - (0 : Int) + (1 : Int) = 3 := rfl
    have h210 : (2 : Int) - (1 : Int) + (0 : Int) = 1 := rfl
    rw [h20, h21, h201, h210, hq3, zero_mul, sub_zero, pow_two]
  rw [hlhs, hrhs]
  calc
    W.cPerp 1 ^ 4 = W.cPerp 1 ^ 3 * W.cPerp 1 := by rw [pow_succ]
    _ = 2 * W.cPerp 1 * W.cPerp 2 * W.cPerp 1 := by rw [hq1_cube]
    _ = 2 * (W.cPerp 1 ^ 2 * W.cPerp 2) := by ring
    _ = 2 * W.cPerp 2 ^ 2 := by rw [hq2_sq]

/-- The integral cohomology ring `H*(Gr_2(4, C); Z)` with Schubert basis
    `1, sigma_1, sigma_2, sigma_{1,1}, sigma_{2,1}, sigma_{2,2}`. -/
private structure Gr24Ring where
  a0 : Int
  a1 : Int
  a2 : Int
  b2 : Int
  a3 : Int
  a4 : Int

private lemma Gr24Ring.ext {x y : Gr24Ring}
    (h0 : x.a0 = y.a0) (h1 : x.a1 = y.a1) (h2 : x.a2 = y.a2)
    (hb : x.b2 = y.b2) (h3 : x.a3 = y.a3) (h4 : x.a4 = y.a4) : x = y := by
  cases x; cases y; congr

private def Gr24Ring.zero : Gr24Ring := ⟨0, 0, 0, 0, 0, 0⟩
private def Gr24Ring.one : Gr24Ring := ⟨1, 0, 0, 0, 0, 0⟩

private def Gr24Ring.add (x y : Gr24Ring) : Gr24Ring :=
  ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2, x.b2 + y.b2, x.a3 + y.a3, x.a4 + y.a4⟩

private def Gr24Ring.neg (x : Gr24Ring) : Gr24Ring :=
  ⟨-x.a0, -x.a1, -x.a2, -x.b2, -x.a3, -x.a4⟩

private def Gr24Ring.mul (x y : Gr24Ring) : Gr24Ring :=
  ⟨x.a0 * y.a0,
   x.a0 * y.a1 + x.a1 * y.a0,
   x.a0 * y.a2 + x.a1 * y.a1 + x.a2 * y.a0,
   x.a0 * y.b2 + x.a1 * y.a1 + x.b2 * y.a0,
   x.a0 * y.a3 + x.a1 * (y.a2 + y.b2) + (x.a2 + x.b2) * y.a1 + x.a3 * y.a0,
   x.a0 * y.a4 + x.a1 * y.a3 + x.a2 * y.a2 + x.b2 * y.b2 + x.a3 * y.a1 + x.a4 * y.a0⟩

private lemma gr24_add_assoc (x y z : Gr24Ring) :
    Gr24Ring.add (Gr24Ring.add x y) z = Gr24Ring.add x (Gr24Ring.add y z) := by
  cases x; cases y; cases z
  apply Gr24Ring.ext <;> dsimp only [Gr24Ring.add] <;> omega

private lemma gr24_zero_add (x : Gr24Ring) : Gr24Ring.add Gr24Ring.zero x = x := by
  cases x
  apply Gr24Ring.ext <;> dsimp only [Gr24Ring.add, Gr24Ring.zero] <;> omega

private lemma gr24_add_zero (x : Gr24Ring) : Gr24Ring.add x Gr24Ring.zero = x := by
  cases x
  apply Gr24Ring.ext <;> dsimp only [Gr24Ring.add, Gr24Ring.zero] <;> omega

private lemma gr24_add_comm (x y : Gr24Ring) : Gr24Ring.add x y = Gr24Ring.add y x := by
  cases x; cases y
  apply Gr24Ring.ext <;> dsimp only [Gr24Ring.add] <;> omega

private lemma gr24_neg_add_cancel (x : Gr24Ring) :
    Gr24Ring.add (Gr24Ring.neg x) x = Gr24Ring.zero := by
  cases x
  apply Gr24Ring.ext <;> dsimp only [Gr24Ring.add, Gr24Ring.neg, Gr24Ring.zero] <;> omega

private lemma gr24_mul_assoc (x y z : Gr24Ring) :
    Gr24Ring.mul (Gr24Ring.mul x y) z = Gr24Ring.mul x (Gr24Ring.mul y z) := by
  cases x; cases y; cases z
  apply Gr24Ring.ext <;> dsimp only [Gr24Ring.mul] <;> ring

private lemma gr24_one_mul (x : Gr24Ring) : Gr24Ring.mul Gr24Ring.one x = x := by
  cases x
  apply Gr24Ring.ext <;> dsimp only [Gr24Ring.mul, Gr24Ring.one] <;> ring

private lemma gr24_mul_one (x : Gr24Ring) : Gr24Ring.mul x Gr24Ring.one = x := by
  cases x
  apply Gr24Ring.ext <;> dsimp only [Gr24Ring.mul, Gr24Ring.one] <;> ring

private lemma gr24_zero_mul (x : Gr24Ring) : Gr24Ring.mul Gr24Ring.zero x = Gr24Ring.zero := by
  cases x
  apply Gr24Ring.ext <;> dsimp only [Gr24Ring.mul, Gr24Ring.zero] <;> ring

private lemma gr24_mul_zero (x : Gr24Ring) : Gr24Ring.mul x Gr24Ring.zero = Gr24Ring.zero := by
  cases x
  apply Gr24Ring.ext <;> dsimp only [Gr24Ring.mul, Gr24Ring.zero] <;> ring

private lemma gr24_left_distrib (x y z : Gr24Ring) :
    Gr24Ring.mul x (Gr24Ring.add y z) = Gr24Ring.add (Gr24Ring.mul x y) (Gr24Ring.mul x z) := by
  cases x; cases y; cases z
  apply Gr24Ring.ext <;> dsimp only [Gr24Ring.mul, Gr24Ring.add] <;> ring

private lemma gr24_right_distrib (x y z : Gr24Ring) :
    Gr24Ring.mul (Gr24Ring.add x y) z = Gr24Ring.add (Gr24Ring.mul x z) (Gr24Ring.mul y z) := by
  cases x; cases y; cases z
  apply Gr24Ring.ext <;> dsimp only [Gr24Ring.mul, Gr24Ring.add] <;> ring

private lemma gr24_mul_comm (x y : Gr24Ring) : Gr24Ring.mul x y = Gr24Ring.mul y x := by
  cases x; cases y
  apply Gr24Ring.ext <;> dsimp only [Gr24Ring.mul] <;> ring

private instance : Zero Gr24Ring := ⟨Gr24Ring.zero⟩
private instance : One Gr24Ring := ⟨Gr24Ring.one⟩
private instance : Add Gr24Ring := ⟨Gr24Ring.add⟩
private instance : Neg Gr24Ring := ⟨Gr24Ring.neg⟩
private instance : Mul Gr24Ring := ⟨Gr24Ring.mul⟩

private instance : CommRing Gr24Ring where
  zero := Gr24Ring.zero
  one := Gr24Ring.one
  add := Gr24Ring.add
  neg := Gr24Ring.neg
  sub x y := Gr24Ring.add x (Gr24Ring.neg y)
  mul := Gr24Ring.mul
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  npow := npowRec
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  add_assoc := gr24_add_assoc
  zero_add := gr24_zero_add
  add_zero := gr24_add_zero
  add_comm := gr24_add_comm
  neg_add_cancel := gr24_neg_add_cancel
  sub_eq_add_neg _ _ := rfl
  mul_assoc := gr24_mul_assoc
  one_mul := gr24_one_mul
  mul_one := gr24_mul_one
  zero_mul := gr24_zero_mul
  mul_zero := gr24_mul_zero
  left_distrib := gr24_left_distrib
  right_distrib := gr24_right_distrib
  mul_comm := gr24_mul_comm

private def gr24Whitney : WhitneySystem Gr24Ring 2 2 where
  c := fun j =>
    if j = 0 then Gr24Ring.one
    else if j = 1 then ⟨0, -1, 0, 0, 0, 0⟩
    else if j = 2 then ⟨0, 0, 0, 1, 0, 0⟩
    else Gr24Ring.zero
  cPerp := fun j =>
    if j = 0 then Gr24Ring.one
    else if j = 1 then ⟨0, 1, 0, 0, 0, 0⟩
    else if j = 2 then ⟨0, 0, 1, 0, 0, 0⟩
    else Gr24Ring.zero
  valid := by
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro j hj
      have h0 : j ≠ 0 := by omega
      have h1 : j ≠ 1 := by omega
      have h2 : j ≠ 2 := by omega
      simp [h0, h1, h2]
      rfl
    · intro j hj
      have h0 : j ≠ 0 := by omega
      have h1 : j ≠ 1 := by omega
      have h2 : j ≠ 2 := by omega
      simp [h0, h1, h2]
      rfl
    · intro j hj
      have h0 : j ≠ 0 := by omega
      have h1 : j ≠ 1 := by omega
      have h2 : j ≠ 2 := by omega
      simp [h0, h1, h2]
      rfl
    · intro d hd
      match d with
      | 1 =>
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        apply Gr24Ring.ext <;> decide
      | 2 =>
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        apply Gr24Ring.ext <;> decide
      | 3 =>
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        apply Gr24Ring.ext <;> decide
      | 4 =>
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        apply Gr24Ring.ext <;> decide
      | n + 5 =>
        apply Finset.sum_eq_zero
        intro r hr
        dsimp only
        have hle : r ≤ n + 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        by_cases hr2 : r ≤ 2
        · have h0 : ((n + 5 - r : Nat) : Int) ≠ 0 := by omega
          have h1 : ((n + 5 - r : Nat) : Int) ≠ 1 := by omega
          have h2 : ((n + 5 - r : Nat) : Int) ≠ 2 := by omega
          simp only [h0, h1, h2, ↓reduceIte]
          exact mul_zero _
        · have h0 : (r : Int) ≠ 0 := by omega
          have h1 : (r : Int) ≠ 1 := by omega
          have h2 : (r : Int) ≠ 2 := by omega
          simp only [h0, h1, h2, ↓reduceIte]
          exact zero_mul _

private theorem part7_gr24_nondegenerate :
    ∃ (R : Type) (_ : CommRing R) (W : WhitneySystem R 2 2),
      schurDet W.cPerp (fun _ : Fin 1 => (1 : Int)) ^ 4 ≠ 0 := by
  refine ⟨Gr24Ring, inferInstance, gr24Whitney, ?_⟩
  have h1 : schurDet gr24Whitney.cPerp (fun _ : Fin 1 => (1 : Int)) = ⟨0, 1, 0, 0, 0, 0⟩ := by
    dsimp only [schurDet]
    rw [Matrix.det_fin_one]
    simp [giambelliMatrix, gr24Whitney]
  rw [h1]
  intro h
  have h4 := congrArg Gr24Ring.a4 h
  have hval : ((⟨0, 1, 0, 0, 0, 0⟩ : Gr24Ring) ^ 4).a4 = 2 := rfl
  rw [hval] at h4
  have h0 : (0 : Gr24Ring).a4 = 0 := rfl
  rw [h0] at h4
  omega

end OMA.P_mo_119273

theorem OMA.solution : type_of% @OMA.S_mo_119273.main :=
  ⟨OMA.P_mo_119273.part1_even_even_sq,
   OMA.P_mo_119273.part2_char2_pontryagin,
   OMA.P_mo_119273.part3_whitney_mod2,
   OMA.P_mo_119273.part4_single_row_giambelli,
   OMA.P_mo_119273.part5_odd_class_counterexample,
   OMA.P_mo_119273.part6_gr24_universal,
   OMA.P_mo_119273.part7_gr24_nondegenerate⟩
