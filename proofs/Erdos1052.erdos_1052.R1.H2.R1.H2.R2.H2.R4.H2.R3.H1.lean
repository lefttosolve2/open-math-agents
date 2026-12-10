import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R4_H2_R3

-- prod_eq_two_mul and prod_primeFactors_pow_self (the unitary-divisor product formula) are cited from the root
-- reduction Erdos1052.erdos_1052.R1, an imported ancestor of this step.
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

open Finset

private lemma unitary_product_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n ∧
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  ⟨hn.2, prod_eq_two_mul hn, prod_primeFactors_pow_self hn.2.ne'⟩

private lemma two_mem_primeFactors_of_up {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors := by
  obtain ⟨hpos, hprod, hself⟩ := unitary_product_eq hn
  by_contra h2
  have hfac2 : n.factorization 2 = 0 := by
    by_contra hne
    exact h2 (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hne)
  have h2n_fac : (2 * n).factorization 2 = 1 := by
    rw [Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, hfac2]
  have hcard_le : n.primeFactors.card ≤ 1 := by
    have hfac_eq := congrArg (fun m => m.factorization 2) hprod
    have hne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by omega
    rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply, h2n_fac] at hfac_eq
    have hge : n.primeFactors.card ≤
        ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
      calc n.primeFactors.card = ∑ _p ∈ n.primeFactors, 1 := by simp
        _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hp2 : p ≠ 2 := fun heq => h2 (heq ▸ hp)
          have hodd : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left hp2
          have hpow : p ^ n.factorization p % 2 = 1 := by rw [Nat.pow_mod, hodd]; norm_num
          have h2d : 2 ∣ 1 + p ^ n.factorization p := Nat.dvd_of_mod_eq_zero (by omega)
          exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).1 h2d
    omega
  have hcases : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 := by omega
  rcases hcases with hc0 | hc1
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp hc0
    rw [hemp, Finset.prod_empty] at hprod hself
    omega
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc1
    rw [hp_eq, Finset.prod_singleton] at hprod hself
    have hmem : p ∈ n.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hpp := Nat.prime_of_mem_primeFactors hmem
    have he1 : 1 ≤ n.factorization p := by
      have : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hmem)
      omega
    have hge2 : 2 ≤ p ^ n.factorization p := by
      calc 2 ≤ p := hpp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hpp.pos he1
    omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R4_H2_R3.H1 := by
  intro n hn
  obtain ⟨hpos, hprod, -⟩ := unitary_product_eq hn
  have h2mem := two_mem_primeFactors_of_up hn
  have h2dvd : 2 ∣ n := Nat.dvd_of_mem_primeFactors h2mem
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv_eq : padicValNat 2 n = n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
  have hv_pos : 0 < padicValNat 2 n := by
    rw [hv_eq]
    exact (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mp h2dvd
  refine ⟨hv_pos, ?_⟩
  have hfactor : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have hpow_dvd : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  have h2n : 2 * n = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' hpow_dvd]
  have hodd : Odd (2 ^ padicValNat 2 n + 1) := by
    obtain ⟨k, hk⟩ := dvd_pow_self (2 : ℕ) hv_pos.ne'
    exact ⟨k, by omega⟩
  have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ (padicValNat 2 n + 1)) :=
    (Nat.coprime_two_right.mpr hodd).pow_right _
  have hfactor' : 2 ^ padicValNat 2 n + 1 ∣ 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    rw [← h2n, add_comm, hv_eq]
    exact hfactor
  exact hcop.dvd_of_dvd_mul_left hfactor'
