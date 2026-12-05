import OMAStatements.S_oeis_a238736
import Mathlib
open OMA.S_oeis_a238736
private abbrev Q (R : Type*) [CommRing R] := QuadraticAlgebra R 2 0
private def w (R : Type*) [CommRing R] : Q R := ⟨0,1⟩
private def x (R : Type*) [CommRing R] : Q R := 1 + w R
private lemma ws (R : Type*) [CommRing R] : w R ^ 2 = 2 := by
  rw [pow_two, show (2:Q R) = 1+1 by ring]
  ext <;> simp [w,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one] <;> ring 
private lemma xs (R : Type*) [CommRing R] : x R ^ 2 = 2*x R + 1 := by
  unfold x
  linear_combination ws R
private lemma xp (R : Type*) [CommRing R] (n : ℕ) : (x R ^ n).im = (pell n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pell,QuadraticAlgebra.im_one]
  | one => simp [pell,x,w,QuadraticAlgebra.im_one,QuadraticAlgebra.im_add]
  | more n h k =>
    rw [pow_add,xs]
    have e : x R ^ n * (2*x R + 1) = x R^(n+1) + x R^(n+1) + x R^n := by rw [pow_succ]; ring
    rw [e]; simp [QuadraticAlgebra.im_add,k,h,pell]; ring
private lemma xb (n : ℕ) : ((x ℤ ^ 2)^n).im = 2 * balancing n := by
  have h := xs ℤ
  induction n using Nat.twoStepInduction with
  | zero => simp [balancing,QuadraticAlgebra.im_one]
  | one => norm_num [balancing,x,w,pow_two,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  | more n a b =>
    have e : (x ℤ^2)^(n+2) = 6 * (x ℤ^2)^(n+1) - (x ℤ^2)^n := by
      rw [pow_add,pow_succ (x ℤ^2) n]; linear_combination (x ℤ^2)^n * (x ℤ^2+2*x ℤ-1)*h
    rw [e]; simp [QuadraticAlgebra.im_sub,QuadraticAlgebra.im_mul,show (6:Q ℤ).re = 6 by rfl,show (6:Q ℤ).im = 0 by rfl,a,b,balancing] <;> ring
private lemma prodB (n : ℕ) : balancing n = (x ℤ^n).re * pell n := by
  have h := xb n
  rw [← pow_mul, Nat.mul_comm, pow_mul,pow_two,QuadraticAlgebra.im_mul,xp] at h
  simp only [Int.cast_id] at h
  nlinarith
private lemma normX (n : ℕ) : (x ℤ^n).re^2 - 2*(x ℤ^n).im^2 = (-1:ℤ)^n := by
  induction n with
  | zero => simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  | succ n h =>
    rw [pow_succ (x ℤ) n, pow_succ (-1)]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, show (x ℤ).re = 1 by rfl, show (x ℤ).im = 1 by rfl]
    linear_combination -h

theorem OMA.solution : type_of% @OMA.S_oeis_a238736.main := by
  intro p hp hlarge
  let R := ZMod p
  have h2 : ((2:ℤ) : ZMod p) ≠ 0 := by norm_cast; intro h; have hh := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h); have := Nat.le_of_dvd (by decide : 0<2) hh; omega
  have hs := legendreSym.eq_one_or_neg_one p h2
  have h8 : legendreSym p 8 = legendreSym p 2 := by
    rw [show (8:ℤ)=2*(2*2) by decide,legendreSym.mul,legendreSym.mul]; rcases hs with e|e <;> rw [e] <;> norm_num
  dsimp only
  rw [h8]
  let n := ((p:ℤ)-legendreSym p 2).toNat
  change (p:ℤ) ∣ pell n ∧ (_ ↔ (p:ℤ)^2 ∣ balancing n)
  have oddp := hp.out.odd_of_ne_two (by omega)
  have split : p = 2*(p/2)+1 := by obtain ⟨k,hk⟩ := oddp; omega
  have hw : w R ^ p = algebraMap R (Q R) ((legendreSym p 2 : ℤ) : R) * w R := by
    rw [legendreSym.eq_pow, map_pow]; rw [show w R ^ p = w R ^ (2*(p/2)+1) from congrArg (fun k : ℕ => w R ^ k) split]; rw [pow_succ,pow_mul,ws]; norm_num; rw [show (algebraMap R (Q R)) 2 = 2 from map_ofNat _ 2]
  haveI : CharP (Q R) p := ⟨fun k => by rw [← map_natCast (algebraMap R (Q R)), ← map_zero (algebraMap R (Q R)), (FaithfulSMul.algebraMap_injective R (Q R)).eq_iff]; exact ZMod.natCast_eq_zero_iff k p⟩
  have hx : x R ^ p = 1 + algebraMap R (Q R) ((legendreSym p 2 : ℤ) : R) * w R := by simp [x,add_pow_char,hw]
  have hn : (x R ^ n).im = 0 := by
    rcases hs with e|e
    · have en : n+1=p := by dsimp [n]; rw [e]; omega
      rw [e] at hx; simp only [Int.cast_one,map_one,one_mul] at hx
      have eq : (x R^n-1)*x R=0 := by rw [sub_mul,← pow_succ,en,hx,one_mul]; simp [x]
      have inv : x R * (w R-1)=1 := by unfold x; linear_combination ws R
      have z := congrArg (fun t : Q R => t*(w R-1)) eq
      simp [mul_assoc,inv] at z
      rw [sub_eq_zero.mp z]; rfl
    · have en : n=p+1 := by dsimp [n]; rw [e]; omega
      rw [en,pow_succ,hx,e]; simp only [Int.cast_neg,Int.cast_one,map_neg,map_one,neg_one_mul]; have eq : (1 + -w R)*x R = -1 := by unfold x; linear_combination -(ws R)
      rw [eq]; simp [QuadraticAlgebra.im_one]
  rw [xp] at hn
  have hd : (p:ℤ) ∣ pell n := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn
  refine ⟨hd, ?_⟩
  have pp : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have cop : ¬ (p:ℤ) ∣ (x ℤ^n).re := by
    intro hr
    have H := normX n
    rw [xp] at H
    have hv : (p:ℤ) ∣ (-1:ℤ)^n := H ▸ dvd_sub (dvd_pow hr (by decide)) (dvd_mul_of_dvd_right (dvd_pow hd (by decide)) _)
    exact pp.not_unit (isUnit_of_dvd_unit hv (isUnit_neg_one.pow n))
  rw [Int.dvd_ediv_iff_mul_dvd hd,← pow_two,prodB]
  have hc := (pp.coprime_iff_not_dvd.mpr cop).pow_left (m := 2)
  constructor
  · exact fun h => dvd_mul_of_dvd_right h _
  · exact fun h => hc.dvd_of_dvd_mul_left h
