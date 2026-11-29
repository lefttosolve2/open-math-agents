import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R1_H1_R1.H1 := by
  intro c a S hc primes divides
  classical
  have hn : ∀ p ∈ S, 1 + p ≠ 0 := by intros; omega
  have hp : ∀ p ∈ S, p ≠ 0 := fun p h => (primes p h).ne_zero
  have prodne := Finset.prod_ne_zero_iff.mpr hp
  have h := (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr hn)
    (mul_ne_zero (by positivity) prodne)).mpr divides 3
  rw [Nat.factorization_prod_apply hn, Nat.factorization_mul (by positivity) prodne,
    Finsupp.add_apply, Nat.factorization_prod_apply hp] at h
  have two : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have base : (2 * (2^a*c)).factorization 3 = c.factorization 3 := by
    rw [Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
      Nat.factorization_mul (by positivity) hc.ne', Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, two]
    simp
  rw [base] at h
  have lower : (S.filter fun p => 3 ∣ 1+p).card ≤ ∑ p ∈ S, (1+p).factorization 3 := by
    rw [Finset.card_filter]
    apply Finset.sum_le_sum
    intro p hpS
    split_ifs with hd
    · exact Nat.prime_three.factorization_pos_of_dvd (hn p hpS) hd
    · exact Nat.zero_le _
  have upper : (∑ p ∈ S, p.factorization 3) ≤ 1 := by
    calc
      _ = ∑ p ∈ S, (if 3 = p then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro p hpS
        simp [(primes p hpS).factorization, Finsupp.single_apply, eq_comm]
      _ ≤ 1 := by simp; split <;> omega
  omega
