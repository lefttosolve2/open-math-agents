import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H2_R1_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R2.H2.R1.H1.R2.H1
-- Credit: @aribradshaw

open scoped BigOperators
open Finset Nat

lemma fac2_mul (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (x * y).factorization 2 = x.factorization 2 + y.factorization 2 := by
  rw [Nat.factorization_mul hx hy]
  exact Finsupp.add_apply x.factorization y.factorization 2

lemma odd_prod (S : Finset ℕ) (h : ∀ p ∈ S, Odd p) : Odd (∏ p ∈ S, p) := by
  induction S using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    exact odd_one
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq]
    exact (h q (Finset.mem_insert_self q T)).mul
      (ih (fun p hp => h p (Finset.mem_insert_of_mem hp)))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H2_R1_H1_R2.H1 := by
  intro c a S hc ha hS hEq
  let b := 2 ^ a * c
  let A := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
  let B := ∏ p ∈ S, (1 + p)
  let P := ∏ p ∈ S, p
  have hA0 : A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by
    rw [add_comm]
    exact Nat.succ_ne_zero _
  have hB0 : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by
    rw [add_comm]
    exact Nat.succ_ne_zero _
  have hc0 : c ≠ 0 := by
    intro hcz
    subst hcz
    exact not_odd_zero hc
  have hb0 : b ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide)) hc0
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have ha0 : a ≠ 0 := by omega
  have h2dvd : 2 ∣ b := dvd_mul_of_dvd_left (dvd_pow_self 2 ha0) c
  have hodd : ∀ p ∈ S, Odd p := by
    intro p hp
    have hp2 : p ≠ 2 := by
      intro hpe
      subst hpe
      exact (hS 2 hp).2 h2dvd
    exact (hS p hp).1.odd_of_ne_two hp2
  have hP2 : P.factorization 2 = 0 :=
    factorization_eq_zero_of_not_dvd (odd_prod S hodd).not_two_dvd_nat
  have h2c : c.factorization 2 = 0 := factorization_eq_zero_of_not_dvd hc.not_two_dvd_nat
  have hAB : (A * B).factorization 2 = A.factorization 2 + B.factorization 2 :=
    fac2_mul A B hA0 hB0
  rw [hEq] at hAB
  have hR : ((2 * b) * P).factorization 2 = a + 1 := by
    rw [fac2_mul (2 * b) P (mul_ne_zero (by decide) hb0) hP0, hP2, add_zero]
    rw [fac2_mul 2 b (by decide) hb0, Nat.Prime.factorization_self Nat.prime_two]
    rw [fac2_mul (2 ^ a) c (pow_ne_zero a (by decide)) hc0]
    rw [factorization_pow_self Nat.prime_two, h2c, add_zero]
    omega
  rw [hR] at hAB
  exact hAB.symm
