import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R2.H2.R3.H1

Take the 2-adic valuation of `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`.
Since `4 ≤ S.card`, `1 ≤ n.factorization 2`, so `1 + 2 ^ a` is odd and contributes `0` to the
2-adic valuation, leaving `n.factorization 2 + 1 = ∑ p ∈ n.primeFactors.erase 2, v_2(1 + p ^ e_p)`
with each odd prime term at least `1`.

Credit: @DPS0340
-/

namespace ProofR2H1R2H2R3H1

open OMA.R_Erdos1052_erdos_1052_R2

theorem h1 : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3.H1 := by
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  intro hS4
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  have hn0 : n ≠ 0 := hnpos.ne'
  rw [sum_udiv_eq_prod hn0] at hsum
  have hge1 : ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hp
    have hodd : Odd (p ^ n.factorization p) := ((Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2).pow
    obtain ⟨k, hk⟩ := hodd
    have h2dvd : 2 ∣ 1 + p ^ n.factorization p := ⟨k + 1, by omega⟩
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp h2dvd
  have h2dvdS : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p ^ n.factorization p) := by
    have h1 : ∏ _p ∈ S, (2 : ℕ) ∣ ∏ p ∈ S, (1 + p ^ n.factorization p) := by
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      obtain ⟨hpf, hp2, _⟩ := Finset.mem_filter.mp hp
      have hodd : Odd (p ^ n.factorization p) := ((Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2).pow
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k + 1, by omega⟩
    simpa [Finset.prod_const] using h1
  have h2pow_2n : 2 ^ S.card ∣ 2 * n := by
    rw [← hsum]
    exact h2dvdS.trans (Finset.prod_dvd_prod_of_subset S n.primeFactors _ (Finset.filter_subset _ _))
  have ha1 : 1 ≤ n.factorization 2 := by
    have hv := (Nat.factorization_le_iff_dvd (by positivity : 2 ^ S.card ≠ 0)
      (by positivity : 2 * n ≠ 0)).mpr h2pow_2n 2
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two] at hv
    omega
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hv2eq : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 = (2 * n).factorization 2 :=
    congrArg (fun m => m.factorization 2) hsum
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finset_sum_apply,
    Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hv2eq
  rw [← Finset.add_sum_erase _ _ h2mem] at hv2eq
  have hodd2 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have h2pow : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    intro hdvd
    have h1 : 2 ∣ 1 := (Nat.dvd_add_left h2pow).mp hdvd
    omega
  rw [hodd2, zero_add] at hv2eq
  exact ⟨ha1, by omega, hge1⟩

end ProofR2H1R2H2R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3.H1 :=
  ProofR2H1R2H2R3H1.h1
