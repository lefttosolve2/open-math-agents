import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H4_R1
-- adapted from proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R3.H1.R1.H3.R1.H3.lean by @jojo259

/-!
# Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R3.H1.R1.H3.R1.H3`

Establishes Subbarao's 2-adic support bound `(n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1`
for every unitary perfect number `n`, via the multiplicative unitary-divisor sum identity
`∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`.
-/

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

open scoped BigOperators

private lemma prime_dvd_prod_pow_iff {n : ℕ} (S : Finset ℕ) (hS : S ⊆ n.primeFactors)
    {p : ℕ} (hp : p.Prime) :
    p ∣ (∏ q ∈ S, q ^ n.factorization q) ↔ p ∈ S := by
  constructor
  · intro hd
    obtain ⟨q, hqS, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hS hqS)
    have hpq' : p ∣ q := hp.dvd_of_dvd_pow hpq
    have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq'
    rwa [hpeq]
  · intro hpS
    have hmem : p ∈ n.primeFactors := hS hpS
    have hpos : 0 < n.factorization p := by
      have hne : n.factorization p ≠ 0 := by
        rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
      omega
    have h1 : p ∣ p ^ n.factorization p := dvd_pow_self p (by omega)
    exact h1.trans (Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) hpS)

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H4_R1.H3 := by
  intro n hup
  have hn0 : n ≠ 0 := Nat.ne_of_gt hup.2
  have hprod := prod_eq_two_mul hup
  have hfac_eq := congrArg (fun m : ℕ => m.factorization 2) hprod
  have hrhs : (2 * n).factorization 2 = padicValNat 2 n + 1 := by
    rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_def n Nat.prime_two, add_comm]
  have hlhs : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Nat.factorization_prod (fun p _ => (Nat.add_pos_left one_pos _).ne'),
      Finsupp.finsetSum_apply]
  rw [hlhs, hrhs] at hfac_eq
  calc (n.primeFactors.erase 2).card
      = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
    _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpe := Finset.mem_erase.mp hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpe.2
        have hp_odd : p % 2 = 1 := by
          have hnd : ¬ 2 ∣ p := fun h =>
            hpe.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp h).symm
          omega
        have hpe_odd : p ^ n.factorization p % 2 = 1 := by
          rw [Nat.pow_mod, hp_odd, one_pow]
          rfl
        have h2d : 2 ∣ 1 + p ^ n.factorization p := by omega
        exact Nat.prime_two.factorization_pos_of_dvd (Nat.add_pos_left one_pos _).ne' h2d
    _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 :=
        Finset.sum_le_sum_of_subset (Finset.erase_subset 2 n.primeFactors)
    _ = padicValNat 2 n + 1 := hfac_eq
