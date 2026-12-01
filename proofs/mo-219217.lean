import OMAStatements.S_mo_219217

open WeierstrassCurve

namespace EllipticReductionExample

open OMA.S_mo_219217
open Affine
open scoped Classical

lemma w {A : Type*} [AddCommGroup A] (Q T : A)
    (ha : (2 : ℤ) • T = 0) (ht : T ≠ 0) : ¬ MaximalCyclicGenerator ((2 : ℤ) • Q) := by
  intro h
  let P := (2 : ℤ) • Q
  by_cases hq : Q ∈ AddSubgroup.zmultiples P
  · have b1 : T ∉ AddSubgroup.zmultiples P := by
      intro htP
      obtain ⟨a, hqa⟩ := AddSubgroup.mem_zmultiples_iff.mp hq
      obtain ⟨b, htb⟩ := AddSubgroup.mem_zmultiples_iff.mp htP
      have b2 : P = a • ((2 : ℤ) • P) := by
        change (2 : ℤ) • Q = _
        rw [smul_comm a (2 : ℤ), hqa]
      have a1 : T = a • ((2 : ℤ) • T) := by
        calc
          T = b • P := htb.symm
          _ = b • (a • ((2 : ℤ) • P)) := congrArg (b • ·) b2
          _ = a • ((2 : ℤ) • (b • P)) := by rw [smul_comm b a, smul_comm b (2 : ℤ)]
          _ = a • ((2 : ℤ) • T) := by rw [htb]
      exact ht (by simpa only [ha, smul_zero] using a1)
    have K : P ∈ AddSubgroup.zmultiples (Q + T) :=
      AddSubgroup.mem_zmultiples_iff.mpr ⟨2, by simp [P, smul_add, ha]⟩
    have b3 := h (Q + T) (AddSubgroup.zmultiples_le.mpr K)
      (AddSubgroup.mem_zmultiples (Q + T))
    exact b1 (by simpa using (AddSubgroup.zmultiples P).sub_mem b3 hq)
  · have K : P ∈ AddSubgroup.zmultiples Q := AddSubgroup.mem_zmultiples_iff.mpr ⟨2, rfl⟩
    exact hq (h Q (AddSubgroup.zmultiples_le.mpr K) (AddSubgroup.mem_zmultiples Q))

def k : WeierstrassCurve ℤ := ⟨0, 0, 0, -2, 0⟩

abbrev c (F : Type*) [Field F] := k.map (Int.castRingHom F)

lemma t (F : Type*) [Field F] (r : (2 : F) ≠ 0) : (c F).Δ ≠ 0 := by
  have O : (c F).Δ = (2 : F)^9 := by
    simp [c, k, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.map]
    ring
  rw [O]
  exact pow_ne_zero _ r

lemma m (F : Type*) [Field F] (r : (2 : F) ≠ 0) {x y : F}
    (h : y^2 = x^3 - 2*x) : (c F).toAffine.Nonsingular x y := by
  apply ((c F).toAffine.equation_iff_nonsingular_of_Δ_ne_zero (t F r)).mp
  simpa [Affine.equation_iff, c, k, WeierstrassCurve.map, sub_eq_add_neg,
    mul_comm, mul_left_comm, mul_assoc] using h

lemma E {x y : ℚ} (h : (c ℚ).toAffine.Nonsingular x y) :
    y^2 = x^3 - 2*x := by
  simpa [Affine.equation_iff, c, k, WeierstrassCurve.map, sub_eq_add_neg,
    mul_comm, mul_left_comm, mul_assoc] using h.1

lemma D (F : Type*) [Field F] (r : (2 : F) ≠ 0) {x y : F} (L : y ≠ 0) :
    y ≠ (c F).toAffine.negY x y := by
  have h : y + y ≠ 0 := by rw [← two_mul]; exact mul_ne_zero r L
  intro O
  have a6 : y = -y := by
    simpa [Affine.negY, c, k, WeierstrassCurve.map] using O
  apply h
  linear_combination a6

lemma z {F : Type*} [Field F] [DecidableEq F] (r : (2 : F) ≠ 0) {x y : F} (L : y ≠ 0) :
    let W := (c F).toAffine
    let l := W.slope x x y y
    W.addX x x l = ((3*x^2-2)/(2*y))^2 - 2*x ∧
    W.addY x x y l = ((3*x^2-2)/(2*y)) * (x - W.addX x x l) - y := by
  dsimp
  rw [Affine.slope_of_Y_ne rfl (D F r L)]
  simp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, c, k,
    WeierstrassCurve.map, sub_neg_eq_add, ← two_mul]
  constructor <;> ring

def d : Fin 3 → ℤ := ![18, -21, 8]

lemma j (F : Type*) [Field F] (r : (2 : F) ≠ 0) :
    (c F).toProjective.Nonsingular (fun i => (d i : F)) := by
  have V : (8 : F) ≠ 0 := by
    have : (2 : F)^3 ≠ 0 := pow_ne_zero _ r
    norm_num at this ⊢
    exact this
  have hz : ((d 2 : ℤ) : F) ≠ 0 := by simpa [d] using V
  apply (Projective.nonsingular_of_Z_ne_zero hz).mpr
  apply m F r
  norm_num [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  field_simp
  ring

noncomputable def o (F : Type*) [Field F] : (c F).toAffine.Point :=
  Projective.Point.toAffine (c F).toProjective (fun i => (d i : F))

lemma s (F : Type*) [Field F] (r : (2 : F) ≠ 0) :
    ∃ h, o F = Affine.Point.some ((18 : F)/8) ((-21 : F)/8) h := by
  have V : (8 : F) ≠ 0 := by
    have : (2 : F)^3 ≠ 0 := pow_ne_zero _ r
    norm_num at this ⊢
    exact this
  have hz : ((d 2 : ℤ) : F) ≠ 0 := by simpa [d] using V
  rw [o, Projective.Point.toAffine_of_Z_ne_zero (j F r) hz]
  simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Int.cast_ofNat, Int.cast_neg]
  refine ⟨exampleNonsingular F r ?_, trivial⟩
  field_simp
  ring

lemma u (F : Type*) [Field F] [DecidableEq F] (r : (2 : F) ≠ 0) :
    ¬ MaximalCyclicGenerator (o F) := by
  let W := (c F).toAffine
  let Q : W.Point := .some 2 2 (m F r (by ring))
  let T : W.Point := .some 0 0 (m F r (by ring))
  have ht : T ≠ 0 := Point.some_ne_zero _
  have hT : (2 : ℤ) • T = 0 := by
    rw [two_zsmul]
    exact Point.add_self_of_Y_eq (by
      simp [W, Affine.negY, k, WeierstrassCurve.map])
  have hq : (2 : ℤ) • Q = o F := by
    obtain ⟨h, hmodel⟩ := s F r
    rw [two_zsmul, hmodel]
    change (Affine.Point.some 2 2 _ : W.Point) + Affine.Point.some 2 2 _ = _
    rw [Point.add_self_of_Y_ne (D F r r)]
    obtain ⟨hx, hy⟩ := z r (x := (2 : F)) r
    have V : (8 : F) ≠ 0 := by
      have : (2 : F)^3 ≠ 0 := pow_ne_zero _ r
      norm_num at this ⊢
      exact this
    have h4 : (4 : F) ≠ 0 := by
      have h := pow_ne_zero 2 r
      norm_num at h ⊢
      exact h
    have a2 : W.addX 2 2 (W.slope 2 2 2 2) = (18 : F)/8 := by
      dsimp only [W]
      rw [R]
      field_simp [r, h4, V]
      ring
    have b6 : W.addY 2 2 2 (W.slope 2 2 2 2) = (-21 : F)/8 := by
      dsimp only [W] at a2 ⊢
      rw [L, a2]
      field_simp [r, h4, V]
      ring
    congr 1
  rw [← hq]
  exact w Q T hT ht

lemma B : padicValRat 2 2 = 1 := padicValRat.self (by decide : 1 < (2 : ℕ))

lemma J (n : ℕ) (hn : ¬2 ∣ n) : padicValRat 2 (n : ℚ) = 0 := by
  rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hn]
  rfl

lemma G {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hlt : padicValRat 2 a < padicValRat 2 b) :
    padicValRat 2 (a - b) = padicValRat 2 a := by
  have a3 : a - b ≠ 0 := fun he => hlt.ne (congrArg (padicValRat 2) (sub_eq_zero.mp he))
  have a7 : padicValRat 2 a < padicValRat 2 (-b) := by simpa only [padicValRat.neg] using hlt
  rw [sub_eq_add_neg] at a3 ⊢
  exact padicValRat.add_eq_of_lt a3 ha (neg_ne_zero.mpr hb) a7

-- In the negative valuation range, the lowest valuation terms determine
-- the valuations in the tangent slope and the new first coordinate.
lemma I {x y : ℚ} (O : y^2 = x^3 - 2*x) (hv : padicValRat 2 x < 0) :
    y ≠ 0 ∧ padicValRat 2 (((3*x^2-2)/(2*y))^2 - 2*x) = padicValRat 2 x - 2 := by
  have R : x ≠ 0 := fun e => by simp [e] at hv
  have X : padicValRat 2 (2*x) = 1 + padicValRat 2 x := by
    rw [padicValRat.mul (show (2 : ℚ) ≠ 0 by norm_num) R, B]
  have Y : padicValRat 2 (x^3) = 3 * padicValRat 2 x := by
    rw [padicValRat.pow]
    norm_num
  have Z : padicValRat 2 (y^2) = 3 * padicValRat 2 x := by
    rw [O, G (pow_ne_zero _ R) (mul_ne_zero (by norm_num) R) (by
      rw [Y, X]; omega), Y]
  have L : y ≠ 0 := fun eq => by simp [eq] at Z; omega
  have b7 : 2 * padicValRat 2 y = 3 * padicValRat 2 x := by
    simpa only [padicValRat.pow, Nat.cast_ofNat] using Z
  have S : padicValRat 2 (3*x^2) = 2 * padicValRat 2 x := by
    rw [padicValRat.mul (show (3 : ℚ) ≠ 0 by norm_num) (pow_ne_zero _ R), padicValRat.pow,
      show padicValRat 2 3 = 0 from J 3 (by decide)]
    norm_num
  have a4 : padicValRat 2 (3*x^2-2) = 2 * padicValRat 2 x := by
    rw [G (mul_ne_zero (by norm_num) (pow_ne_zero _ R)) (by norm_num) (by
      rw [S, B]; omega), S]
  have hN : 3*x^2-2 ≠ 0 := fun eq => by simp [eq] at a4; omega
  have hD : 2*y ≠ 0 := mul_ne_zero (by norm_num) L
  have hs : padicValRat 2 ((3*x^2-2)/(2*y)) = 2 * padicValRat 2 x - (1 + padicValRat 2 y) := by
    rw [padicValRat.div hN hD, a4, padicValRat.mul (show (2 : ℚ) ≠ 0 by norm_num) L, B]
  have a5 : padicValRat 2 (((3*x^2-2)/(2*y))^2) = padicValRat 2 x - 2 := by
    rw [padicValRat.pow, hs]
    push_cast
    omega
  refine ⟨hy, ?_⟩
  rw [G (pow_ne_zero _ (div_ne_zero hN hD)) (mul_ne_zero (by norm_num) R) (by
    rw [a5, X]; omega), a5]

abbrev H := (c ℚ).toAffine

def q : H.Point → ℤ
  | .zero => 0
  | .some x _ _ => padicValRat 2 x

lemma C (P : H.Point) (hP : q P < 0) :
    q (P+P) = q P - 2 := by
  cases P with
  | zero => simp [q] at hP
  | some x y K =>
    have h := I (E K) hP
    rw [Point.add_self_of_Y_ne (D ℚ (by norm_num) h.1)]
    change padicValRat 2 ((c ℚ).toAffine.addX x x ((c ℚ).toAffine.slope x x y y)) = padicValRat 2 x - 2
    rw [(z (F := ℚ) (x := x) (by norm_num) h.1).1, h.2]

lemma M : q (o ℚ) < 0 := by
  obtain ⟨h, hp⟩ := s ℚ (by norm_num)
  rw [K]
  change padicValRat 2 ((18 : ℚ)/8) < 0
  have b4 : padicValRat 2 9 = 0 := J 9 (by decide)
  rw [show (18 : ℚ)/8 = 9/(2^2) by norm_num, padicValRat.div (show (9 : ℚ) ≠ 0 by norm_num) (show (2 : ℚ)^2 ≠ 0 by norm_num),
    b4, padicValRat.pow, B]
  norm_num

lemma v : addOrderOf (o ℚ) = 0 := by
  apply addOrderOf_eq_zero_iff.mpr
  intro hfin
  let P := o ℚ
  let f (n : ℕ) : H.Point := (2^n : ℕ) • P
  have hf (n : ℕ) : f (n+1) = f n + f n := by
    simp [f, pow_succ', mul_nsmul, two_nsmul]
  have hneg (n : ℕ) : q (f n) < 0 := by
    induction n with
    | zero => simpa [P, f] using M
    | succ n ih => rw [hf, C _ ih]; omega
  have U : StrictAnti fun n => q (f n) :=
    strictAnti_nat_of_succ_lt fun n => by rw [hf, C _ (hneg n)]; omega
  have a8 : Function.Injective f := fun _ _ eq => U.injective (congrArg q eq)
  let g (n : ℕ) : AddSubgroup.zmultiples P :=
    ⟨f n, AddSubgroup.mem_zmultiples_iff.mpr ⟨(2^n : ℕ), by simp [f]; rfl⟩⟩
  have : Finite (AddSubgroup.zmultiples P) := hfin.finite_zmultiples.to_subtype
  have : Finite ℕ := Finite.of_injective g (fun _ _ eq => a8 (congrArg Subtype.val eq))
  exact not_finite ℕ

end EllipticReductionExample

open EllipticReductionExample OMA.S_mo_219217

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219217.main) := by
  intro h
  obtain ⟨N, hN⟩ := h k (t ℚ (by norm_num)) (o ℚ) v
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (max N 2 + 1)
  have : Fact p.Prime := ⟨hp⟩
  have b5 : 2 < p := by omega
  have r : (2 : ZMod p) ≠ 0 := fun eq => by
    have a9 := (ZMod.natCast_eq_zero_iff 2 p).mp eq
    exact (Nat.not_dvd_of_pos_of_lt (by decide) b5) a9
  have a0 := hN p (by omega)
  unfold ReductionAt at a0
  have b0 := (a0 (t (ZMod p) r)).2 d
    ⟨projectiveCoords_nonsingular ℚ (by norm_num), rfl, j (ZMod p) h2⟩
  exact u (ZMod p) r b0
