import OMAStatements.S_mo_467537
import Mathlib

open OMA.S_mo_467537

namespace OMA.P_mo_467537
open Polynomial OMA.S_mo_467537

lemma h13 : Nat.primeFactors 13 = {13} := Nat.Prime.primeFactors (by norm_num)
lemma h243 : Nat.primeFactors 243 = {3} := by
  rw [show (243:ℕ) = 3^5 by norm_num]; exact Nat.primeFactors_prime_pow (by norm_num) (by norm_num)
lemma f243 : (243:ℕ).factorization 3 = 5 := by
  rw [show (243:ℕ) = 3^5 by norm_num, Nat.Prime.factorization_pow (by norm_num)]; simp
lemma f13 : (13:ℕ).factorization 13 = 1 := Nat.Prime.factorization_self (by norm_num)

lemma fP13 : fPoly 13 = X + C 13 := by
  simp [fPoly, h13, f13]; exact (map_ofNat C 13).symm
lemma fP243 : fPoly 243 = (X + C 3)^5 := by
  simp [fPoly, h243, f243]; rw [map_ofNat C 3]

lemma ad13 : arithDeriv 13 = 1 := by simp [arithDeriv, h13, f13]
lemma ad243 : arithDeriv 243 = 405 := by simp [arithDeriv, h243, f243]
lemma W13 : W 13 243 = -5022 := by norm_num [W, ad13, ad243]

lemma r256 : natRad (13 + 243) = 2 := by
  rw [natRad, show (13 + 243:ℕ) = 2^8 by norm_num, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two]; rfl
lemma r3159 : natRad (13 * 243) = 39 := by
  rw [natRad, Nat.primeFactors_mul (by norm_num) (by norm_num), h13, h243]; decide

lemma gdef : fPoly 13 + fPoly 243 = X + C 13 + (X + C 3)^5 := by rw [fP13, fP243]

lemma gmonic : (X + C (13:ℂ) + (X + C 3)^5).Monic := by
  apply Monic.add_of_right ((monic_X_add_C 3).pow 5)
  rw [degree_X_add_C, degree_pow, degree_X_add_C]; norm_num

lemma gsep : (X + C (13:ℂ) + (X + C 3)^5).Separable := by
  unfold Separable
  have hd : derivative (X + C (13:ℂ) + (X + C 3)^5) = 1 + 5 * (X + C 3)^4 := by
    simp only [derivative_add, derivative_X, derivative_C, derivative_pow, Nat.cast_ofNat]
    rw [show (C (5:ℂ) : ℂ[X]) = 5 from map_ofNat C 5]; ring
  rw [hd]
  refine ⟨C (1/3906282 : ℂ) * (313975 - 21650 * X + 700 * X^2 - 200 * X^3),
    C (1/3906282 : ℂ) * (-188353 - 49805 * X + 3910 * X^2 - 20 * X^3 + 40 * X^4), ?_⟩
  have key : (313975 - 21650 * X + 700 * X^2 - 200 * X^3) * (X + C (13:ℂ) + (X + C 3)^5)
      + (-188353 - 49805 * X + 3910 * X^2 - 20 * X^3 + 40 * X^4) * (1 + 5 * (X + C 3)^4)
      = C (3906282 : ℂ) := by
    simp only [map_ofNat]; ring
  calc _ = C (1/3906282 : ℂ) * ((313975 - 21650 * X + 700 * X^2 - 200 * X^3) * (X + C (13:ℂ) + (X + C 3)^5)
      + (-188353 - 49805 * X + 3910 * X^2 - 20 * X^3 + 40 * X^4) * (1 + 5 * (X + C 3)^4)) := by ring
    _ = 1 := by rw [key, ← C_mul]; norm_num

lemma rad_eval : (polyRad (fPoly 13 + fPoly 243)).eval 0 = 256 := by
  rw [gdef]
  set g := X + C (13:ℂ) + (X + C 3)^5 with hg
  have hnd : g.roots.Nodup := nodup_roots gsep
  have hcard : g.roots.card = g.natDegree := splits_iff_card_roots.mp (IsAlgClosed.splits g)
  have : polyRad g = g := by
    rw [polyRad, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnd.dedup]
    exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq gmonic hcard
  rw [this, hg]; simp; norm_num

end OMA.P_mo_467537

open OMA.P_mo_467537

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_467537.main) := by
  intro h
  have := h 13 243 (by norm_num) (by norm_num) (by norm_num) (by rw [W13]; norm_num)
  rw [rad_eval, W13, r256, r3159] at this
  norm_num at this
