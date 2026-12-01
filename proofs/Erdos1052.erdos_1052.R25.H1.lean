import OMAReductions.R_Erdos1052_erdos_1052_R25
import Mathlib

/-!
# Universal `r`-adic donor flow law for unitary perfect numbers

For any `n > 0` satisfying `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`:
1. Taking `r`-adic valuations for any odd prime `r` yields exact `r`-adic conservation
   (after removing the `p = r` term, which is congruent to `1 mod r` and has `r`-adic valuation `0`),
   the donor in-degree ceiling, and the universal `-1 (mod r)` exclusion criterion.
2. Summing over all odd prime factors `r ∈ n.primeFactors.erase 2` and swapping the order of
   summation yields global odd-valuation conservation.
-/

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R25.H1 := by
  intro n hn hprod
  have hn0 : n ≠ 0 := hn.ne'
  have hfac_all : ∀ r : ℕ, r.Prime → r ≠ 2 →
      n.factorization r =
        ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization r := by
    intro r hr hr2
    have hEq := congrArg (fun x : ℕ => x.factorization r) hprod
    have h2n : (2 * n).factorization r = n.factorization r := by
      rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, Finsupp.add_apply]
      have h2r : (2 : ℕ).factorization r = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hdvd
        have hle := Nat.le_of_dvd (by decide) hdvd
        have hge := hr.two_le
        exact hr2 (by omega)
      rw [h2r, zero_add]
    have hLHS : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization r =
        ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization r := by
      rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finset_sum_apply]
    rw [hLHS, h2n] at hEq
    exact hEq.symm
  have hself_zero : ∀ r : ℕ, r.Prime → r ∈ n.primeFactors →
      (1 + r ^ n.factorization r).factorization r = 0 := by
    intro r hr hr_mem
    have hpos : 0 < n.factorization r :=
      hr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr_mem)
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdvd
    have hrpow : r ∣ r ^ n.factorization r := dvd_pow_self r hpos.ne'
    have h1 : r ∣ 1 := (Nat.dvd_add_left hrpow).mp hdvd
    exact hr.not_dvd_one h1
  constructor
  · intro r hr hr2
    have hall := hfac_all r hr hr2
    refine ⟨?_, ?_, ?_⟩
    · rw [hall]
      by_cases hrmem : r ∈ n.primeFactors
      · rw [← Finset.add_sum_erase _ _ hrmem, hself_zero r hr hrmem, zero_add]
      · rw [Finset.erase_eq_of_notMem hrmem]
    · rw [hall]
      calc (n.primeFactors.filter (fun p => r ∣ 1 + p ^ n.factorization p)).card
          = ∑ _p ∈ n.primeFactors.filter (fun p => r ∣ 1 + p ^ n.factorization p), 1 := by simp
        _ ≤ ∑ p ∈ n.primeFactors.filter (fun p => r ∣ 1 + p ^ n.factorization p),
              (1 + p ^ n.factorization p).factorization r := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hdvd : r ∣ 1 + p ^ n.factorization p := (Finset.mem_filter.mp hp).2
            exact hr.factorization_pos_of_dvd (by positivity) hdvd
        _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization r :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    · have hmod_iff : ∀ a : ℕ, (r ∣ 1 + a) ↔ a % r = r - 1 := by
        intro a
        have hr2le : 2 ≤ r := hr.two_le
        have hlt : a % r < r := Nat.mod_lt a hr.pos
        constructor
        · intro hdvd
          have h0 : (1 + a) % r = 0 := Nat.mod_eq_zero_of_dvd hdvd
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < r by omega)] at h0
          by_cases hlt1 : 1 + a % r < r
          · rw [Nat.mod_eq_of_lt hlt1] at h0
            omega
          · omega
        · intro hmod
          apply Nat.dvd_of_mod_eq_zero
          rw [Nat.add_mod, hmod, Nat.mod_eq_of_lt (show 1 < r by omega)]
          have : 1 + (r - 1) = r := by omega
          rw [this, Nat.mod_self]
      have hfac0 : ¬ r ∣ n ↔ n.factorization r = 0 := by
        rw [hr.dvd_iff_one_le_factorization hn0]
        omega
      rw [hfac0, hall, Finset.sum_eq_zero_iff]
      refine forall₂_congr fun p _ => ?_
      have hp0 : (1 + p ^ n.factorization p).factorization r = 0 ↔ ¬ r ∣ 1 + p ^ n.factorization p := by
        rw [hr.dvd_iff_one_le_factorization (by positivity)]
        omega
      rw [hp0, hmod_iff]
  · calc ∑ r ∈ n.primeFactors.erase 2, n.factorization r
        = ∑ r ∈ n.primeFactors.erase 2,
            ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization r := by
          refine Finset.sum_congr rfl fun r hr => ?_
          obtain ⟨hr2, hrmem⟩ := Finset.mem_erase.mp hr
          exact hfac_all r (Nat.prime_of_mem_primeFactors hrmem) hr2
      _ = ∑ p ∈ n.primeFactors,
            ∑ r ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization r :=
          Finset.sum_comm
