import OMAStatements.S_mo_394892
import Mathlib

open OMA.S_mo_394892
open Polynomial

namespace OMA.P_mo_394892

variable {K : Type} [Field K]

noncomputable def enc : OMA.S_mo_394892.Poly K → Polynomial K
  | [] => 0
  | a :: p => C a + X * enc p

lemma enc_coeff (p : OMA.S_mo_394892.Poly K) (i : ℕ) : (enc p).coeff i = polyCoeff p i := by
  induction p generalizing i with
  | nil => simp [enc, polyCoeff]
  | cons a p ih =>
    cases i <;> simp [enc, polyCoeff, coeff_add, coeff_X_mul, coeff_X_mul_zero, ih]

lemma enc_eq (p q : OMA.S_mo_394892.Poly K) : enc p = enc q ↔ polyEquiv p q := by
  constructor
  · intro h i
    simpa only [enc_coeff] using congrArg (fun r : Polynomial K => r.coeff i) h
  · intro h
    ext i
    simpa only [enc_coeff] using h i

lemma enc_add (p q : OMA.S_mo_394892.Poly K) : enc (polyAdd p q) = enc p + enc q := by
  induction p generalizing q with
  | nil => simp [enc, polyAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [enc, polyAdd]
    | cons b q => simp [enc, polyAdd, ih, map_add, mul_add] <;> ring

lemma enc_smul (a : K) (p : OMA.S_mo_394892.Poly K) : enc (polySmul a p) = C a * enc p := by
  induction p with
  | nil => simp [enc, polySmul]
  | cons b p ih => simp [enc, polySmul, ih, map_mul] <;> ring

lemma enc_mul (p q : OMA.S_mo_394892.Poly K) : enc (polyMul p q) = enc p * enc q := by
  induction p with
  | nil => simp [enc, polyMul]
  | cons a p ih => simp [enc, polyMul, enc_add, enc_smul, ih] <;> ring

lemma enc_surj (p : Polynomial K) : ∃ q : OMA.S_mo_394892.Poly K, enc q = p := by
  induction p using Polynomial.recOnHorner with
  | M0 => exact ⟨[], rfl⟩
  | MC p a _ _ ih =>
    obtain ⟨q, hq⟩ := ih
    use polyAdd q [a]
    simp [enc_add, hq, enc]
  | MX p _ ih =>
    obtain ⟨q, hq⟩ := ih
    use 0 :: q
    simp [enc, hq, mul_comm]

lemma cusp_closed (p q : OMA.S_mo_394892.Poly K) (hp : InCuspRing p) (hq : InCuspRing q) :
    InCuspRing (polyAdd p q) ∧ InCuspRing (polyMul p q) := by
  unfold InCuspRing at *
  rw [← enc_coeff] at hp hq
  constructor
  · rw [← enc_coeff, enc_add, coeff_add, hp, hq, add_zero]
  · rw [← enc_coeff, enc_mul, coeff_mul]
    simp [Finset.Nat.sum_antidiagonal_succ, hp, hq]

lemma cusp_no_iso : ¬ Nonempty (RingIsoToCusp K) := by
  rintro ⟨e⟩
  classical
  let a : OMA.S_mo_394892.Poly K := [0, 0, 1]
  let b : OMA.S_mo_394892.Poly K := [0, 0, 0, 1]
  let u := e.invFun a
  let v := e.invFun b
  have ha : enc a = X ^ 2 := by simp [a, enc, pow_two]
  have hb : enc b = X ^ 3 := by simp [b, enc, pow_succ] <;> ring
  have hu : enc (e.toFun u) = enc a := (enc_eq _ _).2 (e.right_inv a (by simp [a, InCuspRing, polyCoeff]))
  have hv : enc (e.toFun v) = enc b := (enc_eq _ _).2 (e.right_inv b (by simp [b, InCuspRing, polyCoeff]))
  have hm (p q : OMA.S_mo_394892.Poly K) : enc (e.toFun (polyMul p q)) = enc (e.toFun p) * enc (e.toFun q) :=
    ((enc_eq _ _).2 (e.map_mul p q)).trans (enc_mul _ _)
  have hf (p q : OMA.S_mo_394892.Poly K) (h : enc (e.toFun p) = enc (e.toFun q)) : enc p = enc q := by
    calc
      enc p = enc (e.invFun (e.toFun p)) := ((enc_eq _ _).2 (e.left_inv p)).symm
      _ = enc (e.invFun (e.toFun q)) := (enc_eq _ _).2 (e.inv_equiv _ _ ((enc_eq _ _).1 h))
      _ = enc q := (enc_eq _ _).2 (e.left_inv q)
  have hrel : enc u ^ 3 = enc v ^ 2 := by
    have h : enc (polyMul (polyMul u u) u) = enc (polyMul v v) := by
      apply hf
      simp only [hm, hu, hv, ha, hb]
      ring
    simpa only [enc_mul, pow_succ, pow_zero, one_mul] using h
  have hd : enc u ^ 2 ∣ enc v ^ 2 := ⟨enc u, by rw [← hrel]; ring⟩
  obtain ⟨c, hc⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0)).mp hd
  obtain ⟨w, hw⟩ := enc_surj c
  have hdv : enc v = enc (polyMul u w) := by rw [enc_mul, hw]; exact hc
  have he := (enc_eq _ _).2 (e.map_equiv _ _ ((enc_eq _ _).1 hdv))
  rw [hm, hu, hv, ha, hb] at he
  have hx : enc (e.toFun w) = X := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero : (X : Polynomial K) ≠ 0))
    rw [← he]
    ring
  have h := congrArg (fun p : Polynomial K => p.coeff 1) hx
  have hm' := e.to_mem w
  change polyCoeff (e.toFun w) 1 = 0 at hm'
  rw [enc_coeff, hm', coeff_X_one] at h
  exact zero_ne_one h

end OMA.P_mo_394892

open OMA.P_mo_394892

theorem OMA.solution : type_of% @OMA.S_mo_394892.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨x,v,w⟩
      simp [OnQuadricCone, fX, gY, pX, pY, mul_assoc, mul_comm, mul_left_comm]
    · rintro ⟨x,v,w⟩ hx
      change x ≠ 0 at hx
      simp [gY, fX, flopXY, flopYX]
      repeat' constructor
      all_goals first | trivial | (field_simp <;> ring)
    · rintro ⟨x,v,w⟩ ⟨x',v',w'⟩ hn h
      simp [fX] at h
      obtain ⟨rfl, h1, h2, rfl⟩ := h
      change x ≠ 0 ∨ w ≠ 0 at hn
      rcases hn with hx | hw
      · rw [mul_left_cancel₀ hx h2]
      · rw [mul_left_cancel₀ hw h1]
    · rintro ⟨x,z,t⟩ ⟨x',z',t'⟩ hn h
      simp [gY] at h
      obtain ⟨rfl, h1, rfl, h2⟩ := h
      change x ≠ 0 ∨ z ≠ 0 at hn
      rcases hn with hx | hz
      · rw [mul_left_cancel₀ hx h2]
      · rw [mul_left_cancel₀ hz h1]
    · intro v; simp [fX]
    · intro t; simp [gY]
  · intro K _ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro t; simp [pX, pY, curveW, curveX, curveY]
    · intro t ht; simp [flopXY, curveX, curveY]
    · intro a b h
      simp [fX, curveX] at h
      by_cases hz : a * a = 0
      · have ha : a = 0 := (mul_eq_zero.mp hz).elim id id
        have hb : b = 0 := (mul_eq_zero.mp (h.1.symm.trans hz)).elim id id
        rw [ha, hb]
      · apply mul_left_cancel₀ hz
        simpa only [← h.1] using h.2
    · intro a b h
      simp [gY, curveY] at h
      by_cases hz : a * a = 0
      · have ha : a = 0 := (mul_eq_zero.mp hz).elim id id
        have hb : b = 0 := (mul_eq_zero.mp (h.1.symm.trans hz)).elim id id
        rw [ha, hb]
      · apply mul_left_cancel₀ hz
        simpa only [← h.1] using h.2
    · refine ⟨by simp [InCuspRing, polyCoeff], by simp [InCuspRing, polyConst, polyCoeff], cusp_closed, ?_, ?_, cusp_no_iso⟩
      · simp [InCuspRing, polyCoeff, polyX]
      · simp [InCuspRing, polyCoeff, polyMul, polySmul, polyAdd, polyX]
  · intro K _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x w y v h; simpa [fX] using h
    · intro x w hx; simp [flopXY]
    · intro x t hx; simp [flopYX]
    · simp [gY]
    · rintro ⟨p,h⟩
      have hh := h 1 0
      cases p with
      | nil => simpa [poly2MulX, poly2W, polyCoeff] using hh
      | cons a p =>
        cases p <;> simp [poly2MulX, poly2W, polyCoeff] at hh
  · intro L _ A AX AY hAX hAY hix hiy hx hy x
    constructor
    · intro h
      obtain ⟨p,hp,hmon,hcoeff,he⟩ := hix x h
      exact hy x ⟨p,hp,hmon,fun i => hAY _ (hcoeff i),he⟩
    · intro h
      obtain ⟨p,hp,hmon,hcoeff,he⟩ := hiy x h
      exact hx x ⟨p,hp,hmon,fun i => hAX _ (hcoeff i),he⟩
