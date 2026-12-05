import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1
import Mathlib

-- Step AgrawalConjecture.agrawal_conjecture.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction AgrawalConjecture.agrawal_conjecture.R1.H1.R1.H2.R1
-- Credit: @ryanchard

open Polynomial Finset

theorem OMA.solution : OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro h n p hn1 hnp hodd hp hp5 hcop hmf hndvd
  have hn0 : n ≠ 1 := by omega
  have hmfp : n.minFac.Prime := Nat.minFac_prime hn0
  have hmf2 := hmfp.two_le
  have hmf3 : 3 ≤ n.minFac := by
    rcases Nat.lt_or_ge n.minFac 3 with hlt | hge
    · exfalso
      have h2 : n.minFac = 2 := by omega
      have hd := Nat.minFac_dvd n
      rw [h2] at hd
      exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hd)
    · exact hge
  have h21 : 21 ≤ n := by nlinarith
  have hp6 : p % 6 = 1 ∨ p % 6 = 5 := by
    have h2 : ¬ 2 ∣ p := by
      intro hd
      rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
    have h3 : ¬ 3 ∣ p := by
      intro hd
      rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
    omega
  have hdm := Nat.div_add_mod n p
  have hr0 : n % p ≠ 0 := by
    intro hr
    have hpn : p ∣ n := Nat.dvd_of_mod_eq_zero hr
    have hg := Nat.dvd_gcd hpn (dvd_refl p)
    rw [hcop] at hg
    have := Nat.le_of_dvd (by norm_num) hg
    omega
  have hsq : n ^ 2 - 1 = (n + 1) * (n - 1) := by
    rw [show n ^ 2 - 1 = n ^ 2 - 1 ^ 2 by norm_num, Nat.sq_sub_sq]
  have hr1 : n % p ≠ 1 := by
    intro hr
    apply hndvd
    rw [hsq]
    apply Dvd.dvd.mul_left
    exact ⟨n / p, by omega⟩
  have hrlt : n % p < p := Nat.mod_lt _ (by omega)
  have hr2 : n % p ≠ p - 1 := by
    intro hr
    apply hndvd
    rw [hsq]
    apply Dvd.dvd.mul_right
    exact ⟨n / p + 1, by rw [Nat.mul_add, mul_one]; omega⟩
  obtain ⟨q, k, hq, hk, hdvd, hnd⟩ :=
    h n p h21 hnp hodd hmf3 hp hp6 (by omega) (by omega) hmf
  exact ⟨q ^ k, (isPrimePow_nat_iff _).2 ⟨q, k, hq, by omega, rfl⟩, hdvd, hnd⟩
