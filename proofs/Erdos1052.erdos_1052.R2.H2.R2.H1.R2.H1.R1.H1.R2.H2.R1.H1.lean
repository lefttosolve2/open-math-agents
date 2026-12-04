import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R1_H1_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R1.H1.R2.H2.R1.H1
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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R1_H1_R2_H2_R1.H1 := by
  intro a c S ha hc hS u hEq
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let B := ∏ s ∈ S, (1 + s)
  let P := ∏ s ∈ S, s
  have hB0 : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by
    rw [add_comm]
    exact Nat.succ_ne_zero _
  have hc0 : c ≠ 0 := by
    intro hcz
    subst hcz
    exact not_odd_zero hc
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s hs => (hS s hs).1.ne_zero
  have ha0 : a ≠ 0 := by omega
  have h2dvd : 2 ∣ 2 ^ a * c := dvd_mul_of_dvd_left (dvd_pow_self 2 ha0) c
  have hodd : ∀ s ∈ S, Odd s := by
    intro s hs
    have hs2 : s ≠ 2 := by
      intro hse
      subst hse
      exact (hS 2 hs).2 h2dvd
    exact (hS s hs).1.odd_of_ne_two hs2
  have hP2 : P.factorization 2 = 0 :=
    factorization_eq_zero_of_not_dvd (odd_prod S hodd).not_two_dvd_nat
  have h2c : c.factorization 2 = 0 := factorization_eq_zero_of_not_dvd hc.not_two_dvd_nat
  have hmid0 : 2 ^ a * c ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide)) hc0
  have hleft0 : 2 * (2 ^ a * c) ≠ 0 := mul_ne_zero (by decide) hmid0
  have hu0 : u ≠ 0 := by
    intro huz
    have hR : (2 * (2 ^ a * c)) * P ≠ 0 := mul_ne_zero hleft0 hP0
    rw [huz, zero_mul] at hEq
    exact hR hEq.symm
  have hAB : (u * B).factorization 2 = u.factorization 2 + B.factorization 2 :=
    fac2_mul u B hu0 hB0
  rw [hEq] at hAB
  have hR : ((2 * (2 ^ a * c)) * P).factorization 2 = a + 1 := by
    rw [fac2_mul (2 * (2 ^ a * c)) P hleft0 hP0, hP2, add_zero]
    rw [fac2_mul 2 (2 ^ a * c) (by decide) hmid0, Nat.Prime.factorization_self Nat.prime_two]
    rw [fac2_mul (2 ^ a) c (pow_ne_zero a (by decide)) hc0]
    rw [factorization_pow_self Nat.prime_two, h2c, add_zero]
    omega
  have hBle : B.factorization 2 ≤ a + 1 := by
    have hsumv : u.factorization 2 + B.factorization 2 = a + 1 := by
      rw [hR] at hAB
      exact hAB.symm
    omega
  have hge : ∀ s ∈ S, 1 ≤ (1 + s).factorization 2 := by
    intro s hs
    have hdiv : 2 ∣ 1 + s := (hodd s hs).one_add.two_dvd
    have hpos : 1 + s ≠ 0 := by
      rw [add_comm]
      exact Nat.succ_ne_zero _
    have hpow : 2 ^ 1 ∣ 1 + s := by simpa using hdiv
    rw [factorization_def (1 + s) Nat.prime_two]
    exact (padicValNat_dvd_iff_le hpos).mp hpow
  have hprod : B.factorization 2 = ∑ s ∈ S, (1 + s).factorization 2 :=
    factorization_prod_apply fun s _ => by
      rw [add_comm]
      exact Nat.succ_ne_zero _
  have hcard : S.card ≤ ∑ s ∈ S, (1 + s).factorization 2 := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum hge
  rw [← hprod] at hcard
  exact le_trans hcard hBle
