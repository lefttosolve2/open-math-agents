import OMAStatements.S_mo_119273
import Mathlib

-- Problem: mo-119273
-- Upstream: https://mathoverflow.net/questions/119273
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_119273
open OMA.S_mo_119273

theorem part1 {R : Type} [CommRing R] (k : Nat) (a : Fin k → Int) (w : Int → R)
    (hodd : ∀ m : Int, w (2 * m + 1) = 0) :
    schurDet w (doubleEvenPartition a) = (schurDet (fun m => w (2 * m)) a) ^ 2 := by
  let e : Fin k × Fin 2 ≃ Fin (2 * k) := finProdFinEquiv.trans (finCongr (Nat.mul_comm k 2))
  have hv : ∀ x : Fin k × Fin 2, (e x).val = x.2.val + 2 * x.1.val := by
    intro x
    simp [e]
  have hM : (giambelliMatrix w (doubleEvenPartition a)).submatrix e e =
      Matrix.blockDiagonal (fun _ : Fin 2 => giambelliMatrix (fun m => w (2 * m)) a) := by
    ext ⟨i, b⟩ ⟨j, c⟩
    rw [Matrix.submatrix_apply, Matrix.blockDiagonal_apply]
    simp only [giambelliMatrix, doubleEvenPartition]
    have hb := b.isLt
    have hc := c.isLt
    have ha : a ⟨(e (i, b)).val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ = a i := by
      congr 1
      apply Fin.ext
      have := hv (i, b)
      simp only at this ⊢
      omega
    rw [ha, hv, hv]
    by_cases hbc : b = c
    · subst hbc
      rw [if_pos rfl]
      congr 1
      push_cast
      ring
    · rw [if_neg hbc]
      have hbc' : b.val ≠ c.val := fun h => hbc (Fin.ext h)
      rcases (by omega : (b.val = 0 ∧ c.val = 1) ∨ (b.val = 1 ∧ c.val = 0)) with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · convert hodd (a i - (i.val : Int) + (j.val : Int)) using 2
        simp only [h0, h1]
        push_cast
        ring
      · convert hodd (a i - (i.val : Int) + (j.val : Int) - 1) using 2
        simp only [h0, h1]
        push_cast
        ring
  unfold schurDet
  rw [← Matrix.det_submatrix_equiv_self e, hM, Matrix.det_blockDiagonal, Fin.prod_univ_two, sq]

def sqHom {R : Type} [CommRing R] (h2 : ∀ x : R, x + x = 0) : R →+* R where
  toFun := fun x => x ^ 2
  map_one' := one_pow 2
  map_mul' := fun x y => mul_pow x y 2
  map_zero' := by simp
  map_add' := fun x y => by
    have h := h2 (x * y)
    linear_combination h

theorem sq_schur {R : Type} [CommRing R] (h2 : ∀ x : R, x + x = 0) (k : Nat) (a : Fin k → Int)
    (u : Int → R) : (schurDet u a) ^ 2 = schurDet (fun m => (u m) ^ 2) a := by
  have h := RingHom.map_det (sqHom h2) (giambelliMatrix u a)
  have e : (sqHom h2).mapMatrix (giambelliMatrix u a) = giambelliMatrix (fun m => (u m) ^ 2) a := by
    ext i j
    rfl
  rw [e] at h
  exact h

theorem split_sum {R : Type} [CommRing R] (f : Nat → R) (n : Nat) :
    ∑ r ∈ Finset.range (2 * n + 1), f r =
      ∑ r ∈ Finset.range (n + 1), f (2 * r) + ∑ r ∈ Finset.range n, f (2 * r + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1 + 1) + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ (fun r => f (2 * r)) (n + 1),
      Finset.sum_range_succ (fun r => f (2 * r + 1)) n, show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    ring

structure Q where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  x4 : Int
  x5 : Int
  deriving DecidableEq

instance : Zero Q := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
instance : One Q := ⟨⟨1, 0, 0, 0, 0, 0⟩⟩
instance : Add Q := ⟨fun x y => ⟨x.x0 + y.x0, x.x1 + y.x1, x.x2 + y.x2, x.x3 + y.x3, x.x4 + y.x4,
  x.x5 + y.x5⟩⟩
instance : Neg Q := ⟨fun x => ⟨-x.x0, -x.x1, -x.x2, -x.x3, -x.x4, -x.x5⟩⟩
instance : Mul Q := ⟨fun x y => ⟨x.x0 * y.x0,
  x.x0 * y.x1 + x.x1 * y.x0,
  x.x0 * y.x2 + x.x2 * y.x0 + x.x1 * y.x1,
  x.x0 * y.x3 + x.x3 * y.x0 + x.x1 * y.x1,
  x.x0 * y.x4 + x.x4 * y.x0 + x.x1 * y.x2 + x.x2 * y.x1 + x.x1 * y.x3 + x.x3 * y.x1,
  x.x0 * y.x5 + x.x5 * y.x0 + x.x1 * y.x4 + x.x4 * y.x1 + x.x2 * y.x2 + x.x3 * y.x3⟩⟩

theorem add_mk (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Int) :
    (Q.mk a0 a1 a2 a3 a4 a5) + (Q.mk b0 b1 b2 b3 b4 b5) =
      Q.mk (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) (a5 + b5) := rfl

theorem neg_mk (a0 a1 a2 a3 a4 a5 : Int) :
    -(Q.mk a0 a1 a2 a3 a4 a5) = Q.mk (-a0) (-a1) (-a2) (-a3) (-a4) (-a5) := rfl

theorem mul_mk (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Int) :
    (Q.mk a0 a1 a2 a3 a4 a5) * (Q.mk b0 b1 b2 b3 b4 b5) =
      Q.mk (a0 * b0) (a0 * b1 + a1 * b0) (a0 * b2 + a2 * b0 + a1 * b1)
        (a0 * b3 + a3 * b0 + a1 * b1)
        (a0 * b4 + a4 * b0 + a1 * b2 + a2 * b1 + a1 * b3 + a3 * b1)
        (a0 * b5 + a5 * b0 + a1 * b4 + a4 * b1 + a2 * b2 + a3 * b3) := rfl

theorem zero_def : (0 : Q) = Q.mk 0 0 0 0 0 0 := rfl

theorem one_def : (1 : Q) = Q.mk 1 0 0 0 0 0 := rfl

instance : CommRing Q where
  add_assoc := by
    rintro ⟨a0, a1, a2, a3, a4, a5⟩ ⟨b0, b1, b2, b3, b4, b5⟩ ⟨c0, c1, c2, c3, c4, c5⟩
    simp only [add_mk]
    congr 1 <;> ring
  zero_add := by
    rintro ⟨a0, a1, a2, a3, a4, a5⟩
    simp only [zero_def, add_mk]
    congr 1 <;> ring
  add_zero := by
    rintro ⟨a0, a1, a2, a3, a4, a5⟩
    simp only [zero_def, add_mk]
    congr 1 <;> ring
  add_comm := by
    rintro ⟨a0, a1, a2, a3, a4, a5⟩ ⟨b0, b1, b2, b3, b4, b5⟩
    simp only [add_mk]
    congr 1 <;> ring
  neg_add_cancel := by
    rintro ⟨a0, a1, a2, a3, a4, a5⟩
    simp only [neg_mk, add_mk, zero_def]
    congr 1 <;> ring
  mul_assoc := by
    rintro ⟨a0, a1, a2, a3, a4, a5⟩ ⟨b0, b1, b2, b3, b4, b5⟩ ⟨c0, c1, c2, c3, c4, c5⟩
    simp only [mul_mk]
    congr 1 <;> ring
  one_mul := by
    rintro ⟨a0, a1, a2, a3, a4, a5⟩
    simp only [one_def, mul_mk]
    congr 1 <;> ring
  mul_one := by
    rintro ⟨a0, a1, a2, a3, a4, a5⟩
    simp only [one_def, mul_mk]
    congr 1 <;> ring
  left_distrib := by
    rintro ⟨a0, a1, a2, a3, a4, a5⟩ ⟨b0, b1, b2, b3, b4, b5⟩ ⟨c0, c1, c2, c3, c4, c5⟩
    simp only [add_mk, mul_mk]
    congr 1 <;> ring
  right_distrib := by
    rintro ⟨a0, a1, a2, a3, a4, a5⟩ ⟨b0, b1, b2, b3, b4, b5⟩ ⟨c0, c1, c2, c3, c4, c5⟩
    simp only [add_mk, mul_mk]
    congr 1 <;> ring
  mul_comm := by
    rintro ⟨a0, a1, a2, a3, a4, a5⟩ ⟨b0, b1, b2, b3, b4, b5⟩
    simp only [mul_mk]
    congr 1 <;> ring
  zero_mul := by
    rintro ⟨a0, a1, a2, a3, a4, a5⟩
    simp only [zero_def, mul_mk]
    congr 1 <;> ring
  mul_zero := by
    rintro ⟨a0, a1, a2, a3, a4, a5⟩
    simp only [zero_def, mul_mk]
    congr 1 <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec

def cQ (j : Int) : Q :=
  if j = 0 then 1 else if j = 1 then ⟨0, -1, 0, 0, 0, 0⟩ else if j = 2 then ⟨0, 0, 0, 1, 0, 0⟩ else 0

def pQ (j : Int) : Q :=
  if j = 0 then 1 else if j = 1 then ⟨0, 1, 0, 0, 0, 0⟩ else if j = 2 then ⟨0, 0, 1, 0, 0, 0⟩ else 0

theorem validQ : IsWhitneyPair Q 2 2 cQ pQ := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro j hj
    constructor
    · unfold cQ
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · unfold pQ
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · intro j hj
    have hj' : (2 : Int) < j := by exact_mod_cast hj
    unfold cQ
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · intro j hj
    have hj' : (2 : Int) < j := by exact_mod_cast hj
    unfold pQ
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · intro d hd
    by_cases h5 : d ≤ 4
    · interval_cases d <;> decide
    · apply Finset.sum_eq_zero
      intro r hr
      rw [Finset.mem_range] at hr
      by_cases hr2 : r ≤ 2
      · have : pQ ((d - r : Nat) : Int) = 0 := by
          unfold pQ
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [this, mul_zero]
      · have : cQ (r : Int) = 0 := by
          unfold cQ
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [this, zero_mul]

end OMA.Aux_mo_119273

open OMA.S_mo_119273 OMA.Aux_mo_119273 in
theorem OMA.solution : type_of% @OMA.S_mo_119273.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ k a w hodd
    exact part1 k a w hodd
  · intro R _ k a w h2 hodd
    rw [part1 k a w hodd, sq_schur h2]
  · intro R _ k m W h2 hodd
    obtain ⟨c0, p0, hneg, hck, hpm, hsum⟩ := W.valid
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [c0]
    · simp [p0]
    · intro j hj
      beta_reduce
      rw [(hneg (2 * j) (by omega)).1, (hneg (2 * j) (by omega)).2]
      simp
    · intro j hj
      beta_reduce
      rw [hck (2 * j) (by push_cast; omega)]
      simp
    · intro j hj
      beta_reduce
      rw [hpm (2 * j) (by push_cast; omega)]
      simp
    · intro d hd
      have H := hsum (2 * d) (by omega)
      rw [split_sum] at H
      have hoddz : ∑ r ∈ Finset.range d,
          W.c ((2 * r + 1 : Nat) : Int) * W.cPerp ((2 * d - (2 * r + 1) : Nat) : Int) = 0 := by
        apply Finset.sum_eq_zero
        intro r _
        have : W.c ((2 * r + 1 : Nat) : Int) = 0 := by
          have h := (hodd (r : Int)).1
          push_cast
          exact h
        rw [this, zero_mul]
      rw [hoddz, add_zero] at H
      have H2 := congrArg (sqHom h2) H
      rw [map_sum, map_zero] at H2
      rw [← H2]
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_range] at hr
      have e1 : ((2 * r : Nat) : Int) = 2 * (r : Int) := by push_cast; ring
      have e2 : ((2 * d - 2 * r : Nat) : Int) = 2 * ((d - r : Nat) : Int) := by
        rw [show 2 * d - 2 * r = 2 * (d - r) by omega]
        push_cast
        ring
      rw [e1, e2]
      exact (mul_pow _ _ 2).symm
  · intro R _ w i
    refine (Matrix.det_fin_two _).trans ?_
    simp [giambelliMatrix, doubleEvenPartition]
    ring
  · have h1 : schurDet (fun _ : Int => (1 : ZMod 2)) (doubleEvenPartition (fun _ : Fin 1 => (1 : Int)))
        = 0 := by
      refine (Matrix.det_fin_two _).trans ?_
      simp [giambelliMatrix]
    have h2 : schurDet (fun m : Int => ((fun _ : Int => (1 : ZMod 2)) (2 * m)) ^ 2)
        (fun _ : Fin 1 => (1 : Int)) = 1 := by
      refine (Matrix.det_fin_one _).trans ?_
      simp [giambelliMatrix]
    refine ⟨ZMod 2, inferInstance, fun _ => 1, by decide, ?_⟩
    rw [h1, h2]
    decide
  · intro R _ W
    obtain ⟨c0, p0, hneg, hck, hpm, hsum⟩ := W.valid
    have hc3 : W.c 3 = 0 := hck 3 (by norm_num)
    have hc4 : W.c 4 = 0 := hck 4 (by norm_num)
    have hp3 : W.cPerp 3 = 0 := hpm 3 (by norm_num)
    have hp4 : W.cPerp 4 = 0 := hpm 4 (by norm_num)
    have r1 := hsum 1 (by norm_num)
    have r2 := hsum 2 (by norm_num)
    have r3 := hsum 3 (by norm_num)
    have r4 := hsum 4 (by norm_num)
    simp [Finset.sum_range_succ, c0, p0, hc3, hc4, hp3, hp4] at r1 r2 r3 r4
    have s1 : schurDet W.cPerp (fun _ : Fin 1 => (1 : Int)) = W.cPerp 1 := by
      refine (Matrix.det_fin_one _).trans ?_
      simp [giambelliMatrix]
    have s2 : schurDet W.cPerp (fun _ : Fin 2 => (2 : Int)) =
        W.cPerp 2 * W.cPerp 2 - W.cPerp 3 * W.cPerp 1 := by
      refine (Matrix.det_fin_two _).trans ?_
      simp [giambelliMatrix]
    rw [s1, s2, hp3]
    linear_combination (W.cPerp 1) * r3 + 2 * r4
      + (W.cPerp 1 * W.cPerp 2 + W.cPerp 1 ^ 3) * r1 + (-(W.cPerp 1) ^ 2 - 2 * W.cPerp 2) * r2
  · refine ⟨Q, inferInstance, ⟨cQ, pQ, validQ⟩, ?_⟩
    have s1 : schurDet pQ (fun _ : Fin 1 => (1 : Int)) = pQ 1 := by
      refine (Matrix.det_fin_one _).trans ?_
      simp [giambelliMatrix]
    rw [s1]
    decide
