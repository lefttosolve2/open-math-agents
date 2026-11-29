import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R2.H2.R3
-- Credit: @Fd44fdg

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3.H2 := by
  intro n hn
  dsimp only
  intro hS4 hbal2 hge1
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have heven : ∀ q ∈ R, Even (n.factorization q) → (1 + q ^ n.factorization q).factorization 2 = 1 := by
    intro q hq hq_even
    have hq_mem : q ∈ n.primeFactors := (Finset.mem_filter.mp hq).1
    have hq_ne2 : q ≠ 2 := (Finset.mem_filter.mp hq).2.1
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    obtain ⟨k, hk⟩ := hq_even
    have hpow_odd : Odd (q ^ k) := (hq_prime.odd_of_ne_two hq_ne2).pow
    obtain ⟨t, ht⟩ := hpow_odd
    have hval : 1 + q ^ n.factorization q = 2 * (2 * (t * (t + 1)) + 1) := by
      rw [hk, pow_add, ht]
      ring
    have h2_dvd : 2 ^ 1 ∣ 1 + q ^ n.factorization q := by
      rw [pow_one, hval]
      exact dvd_mul_right 2 _
    have h4_ndvd : ¬ 2 ^ 2 ∣ 1 + q ^ n.factorization q := by
      rw [hval]
      intro ⟨m, hm⟩
      omega
    have hge : 1 ≤ (1 + q ^ n.factorization q).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h2_dvd
    have hlt : ¬ 2 ≤ (1 + q ^ n.factorization q).factorization 2 := by
      intro h2
      exact h4_ndvd ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr h2)
    omega
  have hmod3 : ∀ p ∈ S, p % 4 = 3 → 2 ≤ (1 + p).factorization 2 := by
    intro p _ hp3
    have h4_dvd : 2 ^ 2 ∣ 1 + p := ⟨(1 + p) / 4, by omega⟩
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h4_dvd
  have hwt : (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ n.factorization 2 + 1 := by
    rw [hbal2]
    have hR_eq : R = (n.primeFactors.erase 2).filter (fun p => n.factorization p ≠ 1) := by
      ext p
      simp [R, and_assoc, and_left_comm, and_comm]
    have hS_eq : S = (n.primeFactors.erase 2).filter (fun p => ¬ n.factorization p ≠ 1) := by
      ext p
      simp [S, and_assoc, and_left_comm, and_comm]
    have hsplitRS :
        (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) =
          (∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2) +
          (∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2) := by
      rw [hR_eq, hS_eq, Finset.sum_filter_add_sum_filter_not]
    have hR_le : R.card ≤ ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2 := by
      calc
        R.card = ∑ _q ∈ R, 1 := by simp
        _ ≤ ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2 := by
          refine Finset.sum_le_sum fun q hq => hge1 q ?_
          rw [hR_eq] at hq
          exact (Finset.mem_filter.mp hq).1
    have hS_split :
        (∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2) =
          (∑ p ∈ S.filter (fun p => p % 4 = 3), (1 + p ^ n.factorization p).factorization 2) +
          (∑ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1 + p ^ n.factorization p).factorization 2) :=
      (Finset.sum_filter_add_sum_filter_not S (fun p => p % 4 = 3) _).symm
    have hS3_le :
        2 * (S.filter (fun p => p % 4 = 3)).card ≤
          ∑ p ∈ S.filter (fun p => p % 4 = 3), (1 + p ^ n.factorization p).factorization 2 := by
      calc
        2 * (S.filter (fun p => p % 4 = 3)).card =
            ∑ _p ∈ S.filter (fun p => p % 4 = 3), 2 := by simp [mul_comm]
        _ ≤ ∑ p ∈ S.filter (fun p => p % 4 = 3), (1 + p ^ n.factorization p).factorization 2 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
          have hp3 : p % 4 = 3 := (Finset.mem_filter.mp hp).2
          have hfac1 : n.factorization p = 1 := (Finset.mem_filter.mp hpS).2.2
          rw [hfac1, pow_one]
          exact hmod3 p hpS hp3
    have hS1_le :
        (S.filter (fun p => ¬ p % 4 = 3)).card ≤
          ∑ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1 + p ^ n.factorization p).factorization 2 := by
      calc
        (S.filter (fun p => ¬ p % 4 = 3)).card =
            ∑ _p ∈ S.filter (fun p => ¬ p % 4 = 3), 1 := by simp
        _ ≤ ∑ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1 + p ^ n.factorization p).factorization 2 := by
          refine Finset.sum_le_sum fun p hp => hge1 p ?_
          have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
          rw [hS_eq] at hpS
          exact (Finset.mem_filter.mp hpS).1
    have hcardS :
        (S.filter (fun p => p % 4 = 3)).card + (S.filter (fun p => ¬ p % 4 = 3)).card = S.card :=
      by simpa using Finset.sum_filter_add_sum_filter_not S (fun p => p % 4 = 3) (fun _ => (1 : ℕ))
    omega
  exact ⟨heven, hmod3, hwt⟩
