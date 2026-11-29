import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R2.H2.R2
-- Credit: @Lexovian

open OMA.R_Erdos1052_erdos_1052_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2.H1 := by
  intro n hn
  have hpos : 0 < n := hn.2
  have hv1 : 1 ≤ padicValNat 2 n := two_dvd_of_isUnitaryPerfect hn
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2dvd : 2 ∣ n := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := (padicValNat_dvd_iff_le hpos.ne').mpr hv1
    simpa using this
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase _ _ h2mem] at hbal
  have hne1 : 1 + 2 ^ n.factorization 2 ≠ 0 := by positivity
  have hne_prod : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have hodd1 : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    intro h
    have h2pow : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    have h1 : 2 ∣ 1 + 2 ^ n.factorization 2 - 2 ^ n.factorization 2 := Nat.dvd_sub h h2pow
    norm_num at h1
  have hfac_odd : (1 + 2 ^ n.factorization 2).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hodd1
  have hlhs : ((1 + 2 ^ n.factorization 2) *
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)).factorization 2 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Nat.factorization_mul hne1 hne_prod, Finsupp.add_apply, hfac_odd, zero_add,
        Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
  have hrhs : (2 * n).factorization 2 = padicValNat 2 n + 1 := by
    rw [Nat.factorization_mul (by decide) hpos.ne', Finsupp.add_apply,
        Nat.prime_two.factorization_self, hfac2]
    omega
  refine ⟨?_, ?_⟩
  · have h := congrArg (fun x => x.factorization 2) hbal
    rw [hlhs, hrhs] at h
    exact h.symm
  · intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hp_odd : Odd p := hp_prime.odd_of_ne_two hp_ne2
    have hpow_odd : Odd (p ^ n.factorization p) := hp_odd.pow
    have h2dvd_p : 2 ^ 1 ∣ 1 + p ^ n.factorization p := by
      rcases hpow_odd with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      omega
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h2dvd_p
