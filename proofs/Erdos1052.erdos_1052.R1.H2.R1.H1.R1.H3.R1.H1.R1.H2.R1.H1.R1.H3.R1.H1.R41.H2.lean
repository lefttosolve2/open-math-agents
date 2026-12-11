import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R41
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R41.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R41
-- Credit: @cristianuibar
-- H2 := ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 →     (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → n.factorization p = 1 → ∃ c : ℕ, p + 1 = 2 ^ c

-- prod_eq_two_mul is cited from the reduction Erdos1052.erdos_1052.R1, an imported ancestor of this step.
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

open Finset

theorem two_pow_of_min {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors)
    (hp2 : p ≠ 2) (hmin : ∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) (hfac : n.factorization p = 1) :
    ∃ c : ℕ, p + 1 = 2 ^ c := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hn0 : n ≠ 0 := hn.2.ne'
  have hdvd : p + 1 ∣ 2 * n := by
    have h := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    rw [prod_eq_two_mul hn] at h
    simp only [hfac, pow_one] at h
    rwa [add_comm] at h
  have hodd : Odd p := hpp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by
    have := hpp.two_le
    rcases hodd with ⟨k, hk⟩
    omega
  refine ⟨(p + 1).primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro r hr hrd
  by_contra hr2
  have hrodd : Odd r := hr.odd_of_ne_two hr2
  have hcop : Nat.Coprime r 2 := (Nat.coprime_primes hr Nat.prime_two).mpr hr2
  have hrn : r ∣ n := hcop.dvd_of_dvd_mul_left (dvd_trans hrd hdvd)
  have hrmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩
  have hpr : p ≤ r := hmin r hrmem hr2
  obtain ⟨k, hk⟩ := hrd
  rcases hrodd with ⟨a, ha⟩
  rcases hodd with ⟨b, hb⟩
  rcases k with _ | _ | k
  · simp at hk
  · simp at hk
    omega
  · nlinarith

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  exact two_pow_of_min hn hp hp2 hmin hfac
