import OMAStatements.S_mo_296529
import Mathlib

open OMA.S_mo_296529 PowerSeries

namespace JumpProof

abbrev PS := PowerSeries (ZMod 2)

private lemma decomp (f : PS) : f = C (coeff 0 f) + mk (fun n => coeff (n+1) f) * X := by
  ext n
  cases n <;> simp

private lemma sqcoeff (n : ℕ) (f : PS) : coeff n (f ^ 2) = if 2 ∣ n then coeff (n/2) f else 0 := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    let g : PS := mk fun i => coeff (i+1) f
    have H : f ^ 2 = C ((coeff 0 f)^2) + g^2 * X^2 := by
      conv_lhs => rw [decomp f, add_sq]
      have hh : (2 : PS) = 0 := by simpa only [map_ofNat, map_zero] using congrArg (C : ZMod 2 →+* PS) (show (2 : ZMod 2) = 0 by decide)
      rw [hh, zero_mul, zero_mul, add_zero, mul_pow, map_pow]
    rw [H,map_add]
    match n with
    | 0 =>
      have hc (c : ZMod 2) : c^2 = c := by revert c; decide
      simp [hc, coeff_zero_eq_constantCoeff]
    | 1 => simp [coeff_mul_X_pow', show ¬2 ∣ 1 by decide]
    | k+2 =>
      rw [coeff_mul_X_pow, ih k (by omega)]
      simp only [coeff_C, Nat.succ_ne_zero, ite_false, zero_add, g, coeff_mk]
      split_ifs <;> first | rfl | omega | congr 2 <;> omega

private lemma sqexp (f : PS) : f^2 = expand 2 (by decide) f := by ext n; rw [sqcoeff, coeff_expand]

private lemma evenS (n : ℕ) : 2*n ∈ S ↔ n ∈ S := by
  constructor
  · rintro (h | ⟨a,b,hb,h⟩)
    · left; omega
    · cases a with
      | zero => simp at h; omega
      | succ a => right; refine ⟨a,b,hb,?_⟩; rw [pow_succ] at h; nlinarith
  · rintro (rfl | ⟨a,b,hb,rfl⟩)
    · left; rfl
    · right; exact ⟨a+1,b,hb,by rw [pow_succ]; ring⟩

private lemma oddS (n : ℕ) : 2*n+1 ∈ S ↔ 4 ∣ 2*n ∧ (2*n)/4 ∈ B := by
  constructor
  · rintro (h | ⟨a,b,hb,h⟩)
    · omega
    · cases a with
      | zero =>
        simp at h
        have he : 2*n/4 = b := by omega
        exact ⟨by omega,he.symm ▸ hb⟩
      | succ a =>
        rw [pow_succ] at h
        have : 2*n+1 = 2*(2^a*(1+4*b)) := by rw [h]; ring
        omega
  · rintro ⟨h,hb⟩; right; exact ⟨0,_,hb,by simp; omega⟩

open Classical in
private noncomputable def Q : PS := mk fun n => if n ∈ B then 1 else 0
private noncomputable abbrev E := expand (R := ZMod 2) 4 (by decide)

private lemma jEq : J + J^2 = E Q * X := by
  classical
  ext n
  rw [map_add, sqcoeff]
  by_cases h : 2 ∣ n
  · obtain ⟨k,rfl⟩ := h
    simp only [J, coeff_mk, evenS, dvd_mul_right, if_true, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    cases k with
    | zero => simp [S]; decide
    | succ k =>
      rw [show 2*(k+1) = (2*k+1)+1 by omega]
      simp [E, coeff_expand, show ¬4 ∣ 2*k+1 by omega]; split <;> decide
  · obtain ⟨k,hk⟩ : ∃ k, n = 2*k+1 := ⟨n/2,by omega⟩
    subst n
    simp [J, h, oddS, E, coeff_expand, Q, ite_and]

private lemma Brec (n : ℕ) : n ∈ B ↔ n % 4 ≤ 1 ∧ n / 4 ∈ B := by
  by_cases h : n = 0
  · simp [h, B]
  · change (∀ d ∈ Nat.digits 4 n, d ≤ 1) ↔ _
    rw [Nat.digits_eq_cons_digits_div (by decide) h]
    simp [B]

private lemma Qeq : Q = E Q * (1+X) := by
  classical
  rw [mul_add,mul_one]
  ext n
  rw [map_add]
  cases n with
  | zero => simp [Q,E,coeff_expand]
  | succ n =>
    simp only [PowerSeries.coeff_succ_mul_X, E, coeff_expand, Q, coeff_mk]
    rw [Brec (n+1)]
    by_cases h : 4 ∣ n+1
    · simp [h, show ¬4 ∣ n by omega, show (n+1)%4 ≤ 1 by omega]
    · by_cases hh : 4 ∣ n
      · simp [hh,h,show (n+1)%4 ≤ 1 by omega,show (n+1)/4=n/4 by omega]
      · simp [h,hh,show ¬(n+1)%4 ≤ 1 by omega]

end JumpProof
open JumpProof

theorem OMA.solution : type_of% @OMA.S_mo_296529.main := by
  have h4 : Q^4 = E Q := by
    rw [show 4 = 2*2 by decide,pow_mul,sqexp,sqexp]; exact (expand_mul ..).symm
  have hn : Q ≠ 0 := by
    intro h
    have hh := congrArg (coeff 0) h
    simp [Q,B] at hh
  have inv : Q^3*(1+X) = 1 := by
    apply mul_left_cancel₀ hn
    rw [mul_one, ← mul_assoc, ← pow_succ', h4, ← Qeq]
  have hh := congrArg E inv
  simp only [map_mul,map_pow,map_add,map_one,expand_X] at hh
  rw [jEq,mul_pow]
  calc _ = ((E Q)^3*(1+X^4))*X^3 := by ring
       _ = _ := by rw [hh,one_mul]
