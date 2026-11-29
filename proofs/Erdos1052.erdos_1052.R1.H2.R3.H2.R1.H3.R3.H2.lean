import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R3
import Mathlib

open Finset
open scoped BigOperators Classical

private lemma fac_prod {s : Finset ℕ} (f : ℕ → ℕ) (q : ℕ) (h0 : ∀ x ∈ s, f x ≠ 0) :
    (∏ x ∈ s, f x).factorization q = ∑ x ∈ s, (f x).factorization q := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha0 : f a ≠ 0 := h0 a (Finset.mem_insert_self a t)
    have ht0 : ∀ x ∈ t, f x ≠ 0 := fun x hx => h0 x (Finset.mem_insert_of_mem hx)
    have hp0 : (∏ x ∈ t, f x) ≠ 0 := Finset.prod_ne_zero_iff.mpr ht0
    rw [Finset.prod_insert hat, Finset.sum_insert hat, Nat.factorization_mul ha0 hp0,
      Finsupp.add_apply, ih ht0]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R3.H2 := by
  intro n hn hprod
  have hcard : (n.primeFactors.erase 2).card ≤
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    calc
      (n.primeFactors.erase 2).card = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hp2, hpmem⟩ := Finset.mem_erase.mp hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
        obtain ⟨k, hk⟩ := (hpp.odd_of_ne_two hp2).pow (n := n.factorization p)
        have h2dvd : 2 ^ 1 ∣ 1 + p ^ n.factorization p := by omega
        exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h2dvd
  have hsub : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ≤
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 :=
    Finset.sum_le_sum_of_subset (Finset.erase_subset 2 n.primeFactors)
  have hfac : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 := by
    rw [← fac_prod (fun p => 1 + p ^ n.factorization p) 2 (fun _ _ => by positivity),
      hprod, Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.ne', Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, add_comm]
  omega
