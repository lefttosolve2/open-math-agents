import OMAStatements.S_mo_359178
import Mathlib

/-!
# Proof for mo-359178: Failure of infinitesimal lifting on the length-3 punctual Hilbert scheme

We exhibit a first-order tangent pair `(A, B)` over `J 2 = ℂ[X]/(X^2)` inside the punctual
locus of the `(1, x, y)` chart (`witMatA eps` and `witMatB eps`, where `eps = q 2 X`)
and prove it admits no punctual lift `(C, D)` over `J 3 = ℂ[X]/(X^3)`:
- Since `eps * eps = 0`, `witMatA eps` and `witMatB eps` commute and every linear
  combination `u • A + v • B` has vanishing traces of powers `1, 2, 3`.
- Over any lifting ring extension `φ : R →+* S` with square-zero kernel element `t`
  (`φ t = e`, `φ z = 0 → z * t = 0`, and `φ z = 0 ∧ φ w = 0 → z * w = 0`), a punctual lift
  `(C, D)` satisfies `C 2 2 = -C 1 1`, `C 1 1 * D 2 1 = -t^2`, `C 1 1 ^ 2 = t^2`, and
  comparing entry `(2, 1)` of `C * D = D * C` forces `C 0 1 = 2 * t^2`.
- Evaluating `trace (C^2) = 0` yields `6 * t^2 = 0`, contradicting `6 * X^2 ∉ (X^3)` in `J 3`.
-/

namespace OMA.P_mo_359178

open OMA.S_mo_359178 Polynomial

private noncomputable def eps : J 2 := q 2 X

private noncomputable def tee : J 3 := q 3 X

private lemma eps_sq : eps * eps = 0 := by
  have h : eps * eps = q 2 (X ^ 2) := by rw [← sq]; exact (map_pow (q 2) X 2).symm
  rw [h, q, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

private lemma tee_cube : tee ^ 3 = 0 := by
  have h : tee ^ 3 = q 3 (X ^ 3) := (map_pow (q 3) X 3).symm
  rw [h, q, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

private lemma red_tee : red tee = eps := rfl

private lemma exists_mul_tee_sq_of_red_eq_zero {z : J 3} (hz : red z = 0) :
    ∃ u : J 3, z = u * tee ^ 2 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hf2 : q 2 f = 0 := hz
  rw [q, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hf2
  obtain ⟨r, hr⟩ := hf2
  refine ⟨q 3 r, ?_⟩
  calc
    Ideal.Quotient.mk (Ideal.span {(X : ℂ[X]) ^ 3}) f = q 3 f := rfl
    _ = q 3 (r * X ^ 2) := by rw [hr, mul_comm]
    _ = q 3 r * tee ^ 2 := by simp [tee, q]

private lemma mul_tee_of_red_eq_zero {z : J 3} (hz : red z = 0) : z * tee = 0 := by
  obtain ⟨u, rfl⟩ := exists_mul_tee_sq_of_red_eq_zero hz
  rw [mul_assoc, ← pow_succ, tee_cube, mul_zero]

private lemma mul_of_red_eq_zero {z w : J 3} (hz : red z = 0) (hw : red w = 0) :
    z * w = 0 := by
  obtain ⟨u, rfl⟩ := exists_mul_tee_sq_of_red_eq_zero hz
  obtain ⟨v, rfl⟩ := exists_mul_tee_sq_of_red_eq_zero hw
  calc
    (u * tee ^ 2) * (v * tee ^ 2) = u * v * tee * tee ^ 3 := by ring
    _ = 0 := by rw [tee_cube, mul_zero]

private lemma six_tee_sq_ne_zero : (6 : J 3) * tee ^ 2 ≠ 0 := by
  intro h
  have hq : q 3 (6 * X ^ 2) = 0 := by
    rw [map_mul, map_pow, map_ofNat]
    exact h
  rw [q, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hq
  obtain ⟨r, hr⟩ := hq
  have hc := congrArg (fun p : ℂ[X] => p.coeff 2) hr
  have hL : ((6 : ℂ[X]) * X ^ 2).coeff 2 = 6 := by
    rw [show (6 : ℂ[X]) = C 6 from rfl, coeff_C_mul_X_pow]
    simp
  have hR : ((X : ℂ[X]) ^ 3 * r).coeff 2 = 0 := by
    rw [coeff_X_pow_mul']
    norm_num
  rw [hL, hR] at hc
  norm_num at hc

private def witMatA {R : Type} [CommRing R] (e : R) : Mat R :=
  !![0, 0, 0; 1, e, 0; 0, 0, -e]

private def witMatB {R : Type} [CommRing R] (e : R) : Mat R :=
  !![0, 0, 0; 0, 0, 0; 1, -e, 0]

private lemma witMatA_11 {R : Type} [CommRing R] (e : R) : witMatA e 1 1 = e := rfl
private lemma witMatA_21 {R : Type} [CommRing R] (e : R) : witMatA e 2 1 = 0 := rfl
private lemma witMatA_12 {R : Type} [CommRing R] (e : R) : witMatA e 1 2 = 0 := rfl
private lemma witMatB_21 {R : Type} [CommRing R] (e : R) : witMatB e 2 1 = -e := rfl
private lemma witMatB_11 {R : Type} [CommRing R] (e : R) : witMatB e 1 1 = 0 := rfl
private lemma witMatB_22 {R : Type} [CommRing R] (e : R) : witMatB e 2 2 = 0 := rfl

private lemma punctual_witMat {R : Type} [CommRing R] (e : R) (he : e * e = 0) :
    punctual (witMatA e) (witMatB e) := by
  have he2 : e ^ 2 = 0 := by rw [sq, he]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [witMatA]
  · intro i
    fin_cases i <;> simp [witMatB]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      · simp [witMatA, witMatB, Matrix.mul_apply, Fin.sum_univ_three]
        try (ring_nf; simp [he2])
  · intro u v k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl
    · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, witMatA, witMatB]
    · change Matrix.trace ((u • witMatA e + v • witMatB e) ^ 2) = 0
      rw [pow_two]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, witMatA, witMatB]
      ring_nf
      simp [he2]
    · change Matrix.trace ((u • witMatA e + v • witMatB e) ^ 3) = 0
      rw [pow_succ, pow_two]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, witMatA, witMatB]

private lemma lift_obstruction {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (t : R) (e : S) (hφt : φ t = e)
    (ht_mul : ∀ z : R, φ z = 0 → z * t = 0)
    (hmul : ∀ z w : R, φ z = 0 → φ w = 0 → z * w = 0)
    (C D : Mat R) (hCD : punctual C D)
    (hCA : C.map φ = witMatA e) (hDB : D.map φ = witMatB e) :
    (6 : R) * t ^ 2 = 0 := by
  rcases hCD with ⟨hC0, hD0, hcomm, htr⟩
  have hC00 : C 0 0 = 0 := by simpa using hC0 0
  have hC10 : C 1 0 = 1 := by simpa using hC0 1
  have hC20 : C 2 0 = 0 := by simpa using hC0 2
  have hD20 : D 2 0 = 1 := by simpa using hD0 2
  have htrC : Matrix.trace C = 0 := by simpa using htr 1 0 0
  have hC22 : C 2 2 = -C 1 1 := by
    rw [Matrix.trace, Fin.sum_univ_three] at htrC
    dsimp [Matrix.diag] at htrC
    rw [hC00] at htrC
    exact eq_neg_of_add_eq_zero_right (by simpa using htrC)
  have hrC11 : φ (C 1 1 - t) = 0 := by
    have h := congrFun (congrFun hCA 1) 1
    rw [Matrix.map_apply, witMatA_11] at h
    rw [map_sub, h, hφt, sub_self]
  have hrD21 : φ (D 2 1 + t) = 0 := by
    have h := congrFun (congrFun hDB 2) 1
    rw [Matrix.map_apply, witMatB_21] at h
    rw [map_add, h, hφt, neg_add_cancel]
  have hrC21 : φ (C 2 1) = 0 := by
    have h := congrFun (congrFun hCA 2) 1
    rwa [Matrix.map_apply, witMatA_21] at h
  have hrC12 : φ (C 1 2) = 0 := by
    have h := congrFun (congrFun hCA 1) 2
    rwa [Matrix.map_apply, witMatA_12] at h
  have hrD11 : φ (D 1 1) = 0 := by
    have h := congrFun (congrFun hDB 1) 1
    rwa [Matrix.map_apply, witMatB_11] at h
  have hrD22 : φ (D 2 2) = 0 := by
    have h := congrFun (congrFun hDB 2) 2
    rwa [Matrix.map_apply, witMatB_22] at h
  have hC11_D21 : C 1 1 * D 2 1 = -t ^ 2 := by
    have h1 := hmul _ _ hrC11 hrD21
    have h2 := ht_mul _ hrC11
    have h3 := ht_mul _ hrD21
    have hid :
        C 1 1 * D 2 1 + t ^ 2 =
          (C 1 1 - t) * (D 2 1 + t) - (C 1 1 - t) * t + (D 2 1 + t) * t := by
      ring
    rw [h1, h2, h3] at hid
    exact eq_neg_of_add_eq_zero_left (by simpa using hid)
  have hC11_sq : C 1 1 ^ 2 = t ^ 2 := by
    have h1 := hmul _ _ hrC11 hrC11
    have h2 := ht_mul _ hrC11
    have hid :
        C 1 1 ^ 2 - t ^ 2 = (C 1 1 - t) * (C 1 1 - t) + 2 * ((C 1 1 - t) * t) := by
      ring
    rw [h1, h2] at hid
    exact sub_eq_zero.mp (by simpa using hid)
  have hCD21 : (C * D) 2 1 = t ^ 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_three, hC20, hC22, hmul _ _ hrC21 hrD11]
    rw [zero_mul, zero_add, zero_add, neg_mul, hC11_D21, neg_neg]
  have hDC21 : (D * C) 2 1 = C 0 1 - t ^ 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_three, hD20, hmul _ _ hrD22 hrC21]
    rw [one_mul, add_zero, mul_comm (D 2 1) (C 1 1), hC11_D21, ← sub_eq_add_neg]
  have h21 : t ^ 2 = C 0 1 - t ^ 2 := by
    calc
      t ^ 2 = (C * D) 2 1 := hCD21.symm
      _ = (D * C) 2 1 := by rw [hcomm]
      _ = C 0 1 - t ^ 2 := hDC21
  have hC01 : C 0 1 = 2 * t ^ 2 := by
    calc
      C 0 1 = (C 0 1 - t ^ 2) + t ^ 2 := by ring
      _ = t ^ 2 + t ^ 2 := by rw [← h21]
      _ = 2 * t ^ 2 := by ring
  have hCC00 : (C * C) 0 0 = C 0 1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_three, hC00, hC10, hC20]
    ring
  have hCC11 : (C * C) 1 1 = C 0 1 + t ^ 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_three, hC10, hmul _ _ hrC12 hrC21,
      show C 1 1 * C 1 1 = C 1 1 ^ 2 from (sq _).symm, hC11_sq]
    ring
  have hCC22 : (C * C) 2 2 = t ^ 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_three, hC20, hC22, hmul _ _ hrC21 hrC12,
      neg_mul_neg, show C 1 1 * C 1 1 = C 1 1 ^ 2 from (sq _).symm, hC11_sq]
    ring
  have htrC2 : Matrix.trace (C ^ 2) = 0 := by simpa using htr 1 0 1
  rw [pow_two, Matrix.trace, Fin.sum_univ_three] at htrC2
  dsimp [Matrix.diag] at htrC2
  rw [hCC00, hCC11, hCC22, hC01] at htrC2
  calc
    (6 : R) * t ^ 2 = 2 * t ^ 2 + (2 * t ^ 2 + t ^ 2) + t ^ 2 := by ring
    _ = 0 := htrC2

end OMA.P_mo_359178

theorem OMA.solution : type_of% @OMA.S_mo_359178.main := by
  refine ⟨OMA.P_mo_359178.witMatA OMA.P_mo_359178.eps,
    OMA.P_mo_359178.witMatB OMA.P_mo_359178.eps,
    OMA.P_mo_359178.punctual_witMat OMA.P_mo_359178.eps OMA.P_mo_359178.eps_sq, ?_⟩
  rintro ⟨C, D, hCD, hCA, hDB⟩
  exact OMA.P_mo_359178.six_tee_sq_ne_zero
    (OMA.P_mo_359178.lift_obstruction OMA.S_mo_359178.red OMA.P_mo_359178.tee
      OMA.P_mo_359178.eps OMA.P_mo_359178.red_tee
      (fun _ => OMA.P_mo_359178.mul_tee_of_red_eq_zero)
      (fun _ _ => OMA.P_mo_359178.mul_of_red_eq_zero)
      C D hCD hCA hDB)
