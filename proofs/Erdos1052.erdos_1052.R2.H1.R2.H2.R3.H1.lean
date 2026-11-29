import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R2.H2.R3
-- Credit: @Fd44fdg

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3.H1 := by
  intro n hn
  dsimp only
  intro hS4
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  have hn0 : n ≠ 0 := hpos.ne'
  rw [sum_udiv_eq_prod hn0] at hsum
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  have hS_sub : S ⊆ n.primeFactors := Finset.filter_subset _ _
  have h2_pow_dvd : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hS_sub hp)
    have hp_ne2 : p ≠ 2 := (Finset.mem_filter.mp hp).2.1
    obtain ⟨k, hk⟩ := (hp_prime.odd_of_ne_two hp_ne2).pow (n := n.factorization p)
    exact ⟨k + 1, by omega⟩
  have hS_dvd_all : (∏ p ∈ S, (1 + p ^ n.factorization p)) ∣ 2 * n := by
    rw [← hsum]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hS_sub
  have h4_dvd : 2 ^ 2 ∣ 2 * n :=
    dvd_trans (pow_dvd_pow 2 (by omega : 2 ≤ S.card)) (dvd_trans h2_pow_dvd hS_dvd_all)
  have h2_dvd_n : 2 ∣ n := by
    obtain ⟨k, hk⟩ := h4_dvd
    exact ⟨k, by omega⟩
  have h2_mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2_dvd_n, hn0⟩
  have h2_fac : 1 ≤ n.factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 h2_dvd_n
  have hodd_ge1 : ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hp_mem : p ∈ n.primeFactors := (Finset.mem_erase.mp hp).2
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    obtain ⟨k, hk⟩ := (hp_prime.odd_of_ne_two hp_ne2).pow (n := n.factorization p)
    have h2_dvd_p : 2 ∣ 1 + p ^ n.factorization p := ⟨k + 1, by omega⟩
    exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by positivity) h2_dvd_p
  have hbal2 :
      n.factorization 2 + 1 =
        ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    have hsplit :
        (1 + 2 ^ n.factorization 2) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
          2 * n := by
      rw [Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2_mem]
      exact hsum
    have hfac_eq := congrArg (fun x => x.factorization 2) hsplit
    have hprod_ne : (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) ≠ 0 :=
      (Finset.prod_pos fun _ _ => by positivity).ne'
    rw [Nat.factorization_mul (by positivity) hprod_ne,
      Nat.factorization_prod (fun _ _ => by positivity),
      Nat.factorization_mul (by decide) hn0] at hfac_eq
    simp only [Finsupp.add_apply, Finsupp.finsetSum_apply] at hfac_eq
    have h2_self : (2 : ℕ).factorization 2 = 1 := by
      rw [Nat.Prime.factorization_self Nat.prime_two]
    have h1_add_2 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have hd : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
      omega
    rw [h2_self, h1_add_2] at hfac_eq
    omega
  exact ⟨h2_fac, hbal2, hodd_ge1⟩
