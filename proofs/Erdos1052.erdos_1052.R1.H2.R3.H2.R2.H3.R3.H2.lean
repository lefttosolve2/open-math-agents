import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R3

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R3.H2
-- Credit: @filandra

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R3.H2 := by
  intro n hn hprod
  have h2 : Nat.Prime 2 := by norm_num
  have hne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := by intro p _; omega
  have hpf := Nat.factorization_prod hne
  have hsum : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
    rw [hpf, Finsupp.finsetSum_apply]
  have hrhs : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by norm_num : (2:ℕ) ≠ 0) (by omega : n ≠ 0), Finsupp.add_apply,
      h2.factorization_self]
    omega
  have hper : ∀ p ∈ n.primeFactors, p ≠ 2 → 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp hp2
    have hprime := (Nat.mem_primeFactors.mp hp).1
    have hodd : Odd p := hprime.odd_of_ne_two hp2
    have heven : Even (1 + p ^ n.factorization p) := by
      rw [add_comm]
      exact hodd.pow.add_one
    have hdvd : 2 ∣ 1 + p ^ n.factorization p := even_iff_two_dvd.mp heven
    exact h2.factorization_pos_of_dvd (by omega) hdvd
  have hle : ∑ p ∈ n.primeFactors.erase 2, 1 ≤
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
    calc ∑ p ∈ n.primeFactors.erase 2, 1
        ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 :=
            Finset.sum_le_sum (fun p hp => by
              rw [Finset.mem_erase] at hp; exact hper p hp.2 hp.1)
      _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by intro p _ _; omega)
  calc (n.primeFactors.erase 2).card
      = ∑ p ∈ n.primeFactors.erase 2, 1 := by simp
    _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := hle
    _ = (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 := hsum.symm
    _ = (2 * n).factorization 2 := by rw [hprod]
    _ = n.factorization 2 + 1 := hrhs

