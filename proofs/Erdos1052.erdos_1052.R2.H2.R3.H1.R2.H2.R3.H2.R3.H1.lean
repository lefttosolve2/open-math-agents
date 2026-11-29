import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3_H2_R3
import Mathlib

/-! Primes congruent to `2` mod `3` with an odd exponent each contribute a factor of `3`. -/

open Finset Nat

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3_H2_R3.H1 := by
  intro P e
  have hthree : (3 : ℕ).Prime := prime_three
  have hdiv : ∀ {p : ℕ}, p % 3 = 2 → Odd (e p) → 3 ∣ 1 + p ^ e p := by
    intro p hmod hodd
    rcases hodd with ⟨k, hk⟩
    rw [Nat.dvd_iff_mod_eq_zero, hk]
    have hpow : p ^ (2 * k + 1) % 3 = 2 := by
      rw [Nat.pow_mod, hmod]
      have h2 : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
        calc
          2 ^ (2 * k + 1) = 2 ^ (1 + 2 * k) := by rw [Nat.add_comm]
          _ = 2 ^ 1 * 2 ^ (2 * k) := by rw [pow_add]
          _ = 2 * (2 ^ 2) ^ k := by rw [pow_one, pow_mul]
          _ = 2 * 4 ^ k := by norm_num
      rw [h2, Nat.mul_mod, Nat.pow_mod]
      norm_num
    rw [Nat.add_mod, hpow]
  have hge : ∀ {p : ℕ}, p % 3 = 2 → Odd (e p) →
      1 ≤ (1 + p ^ e p).factorization 3 := by
    intro p hmod hodd
    exact hthree.factorization_pos_of_dvd (by positivity) (hdiv hmod hodd)
  have hprod :
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3 =
        ∑ p ∈ P, (1 + p ^ e p).factorization 3 := by
    rw [Nat.factorization_prod (S := P) (g := fun p => 1 + p ^ e p)
        (fun _ _ => by positivity), Finsupp.finset_sum_apply]
  set S := P.filter fun p => p % 3 = 2 ∧ Odd (e p)
  have hS : S ⊆ P := filter_subset _ _
  calc
    S.card = ∑ p ∈ S, 1 := by rw [card_eq_sum_ones]
    _ ≤ ∑ p ∈ S, (1 + p ^ e p).factorization 3 := by
      refine sum_le_sum fun p hp => ?_
      have hmem := (mem_filter.mp hp).2
      exact hge hmem.1 hmem.2
    _ ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 3 := sum_le_sum_of_subset hS
    _ = (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := hprod.symm
