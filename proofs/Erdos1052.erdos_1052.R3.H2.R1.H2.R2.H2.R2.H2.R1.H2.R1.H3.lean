import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1_H2_R1.H3 := by
  intro n _hpos hsum
  set E := n.primeFactors.erase 2
  set F := E.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))
  have hge1 : ∀ p ∈ E, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    obtain ⟨hp2, hp_mem⟩ := Finset.mem_erase.mp hp
    have hodd := (Nat.prime_of_mem_primeFactors hp_mem).odd_of_ne_two hp2
    have h2d : 2 ∣ 1 + p ^ n.factorization p := by
      rw [add_comm, ← even_iff_two_dvd]
      exact hodd.pow.add_one
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2d
  have hge2 : ∀ p ∈ F, 2 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    obtain ⟨_hpE, hp4, hodd⟩ := Finset.mem_filter.mp hp
    obtain ⟨k, hk⟩ := hodd
    have hpow4 : (p ^ (2 * k + 1)) % 4 = 3 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      have hp2 : (p ^ 2) % 4 = 1 := by rw [sq, Nat.mul_mod, hp4]
      rw [hp2, one_pow, Nat.one_mod, hp4]
    have h4d : 2 ^ 2 ∣ 1 + p ^ n.factorization p := by
      rw [hk]
      omega
    have hle := (Nat.factorization_le_iff_dvd (by norm_num) (by omega : 1 + p ^ n.factorization p ≠ 0)).mpr h4d 2
    rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same] at hle
    exact hle
  have hterm : ∀ p ∈ E, (if p ∈ F then 2 else 1) ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    split_ifs with h
    · exact hge2 p h
    · exact hge1 p hp
  have hsum_le : ∑ p ∈ E, (if p ∈ F then 2 else 1) ≤
      ∑ p ∈ E, (1 + p ^ n.factorization p).factorization 2 :=
    Finset.sum_le_sum hterm
  have hrewrite : ∑ p ∈ E, (if p ∈ F then 2 else 1) = E.card + F.card := by
    have hsplit : ∀ p ∈ E, (if p ∈ F then 2 else 1) = 1 + (if p ∈ F then 1 else 0) := by
      intro p _; split_ifs <;> omega
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hFsub : F ⊆ E := Finset.filter_subset _ _
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hFsub]
    simp
  rw [hrewrite, hsum] at hsum_le
  exact hsum_le
