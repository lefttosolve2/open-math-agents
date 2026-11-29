import OMAStatements.S_oeis_a092967
import Mathlib

open OMA.S_oeis_a092967

private theorem cap (p : ℕ) (h : IsCandidate 4 p) : p ≤ 7 := by
  have hs : (p - 1).primeFactors ⊆ ({2, 3} : Finset ℕ) := by
    intro q hq
    have hpq := Nat.prime_of_mem_primeFactors hq
    have hq4 := h.2.2 q hpq (Nat.dvd_of_mem_primeFactors hq)
    have hq2 := hpq.two_le
    interval_cases q <;> norm_num at *
  have hd := Finset.prod_dvd_prod_of_subset _ _ id hs
  change (∏ q ∈ (p-1).primeFactors, q) ∣ (∏ q ∈ ({2,3} : Finset ℕ), q) at hd
  rw [Nat.prod_primeFactors_of_squarefree h.2.1] at hd
  have hl : p - 1 ≤ 6 := Nat.le_of_dvd (by decide) (by simpa using hd)
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a092967.main) := by
  intro h
  have h7 : IsCandidate 4 7 := by
    refine ⟨by decide, by decide +kernel, ?_⟩
    intro q hq hd
    have hq6 : q ≤ 6 := Nat.le_of_dvd (by decide) hd
    have hq2 := hq.two_le
    interval_cases q <;> norm_num at *
  have hh := h 4 7 (by decide) h7 cap
  rw [show 4 - 1 = 3 by decide, Nat.nth_prime_three_eq_seven] at hh
  exact (by decide : (7 - 1 : ℕ).divisors.card ≠ 7 - 1) hh