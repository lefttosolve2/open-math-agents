import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1
/-! Seed-core factorization and odd-part seed divisibility. -/

private lemma u_eq_seed_mul_c {c a : ℕ} (hc : Odd c) (ha5 : 5 ≤ a) :
    ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have h2a0 : 2 ^ a ≠ 0 := by positivity
  have h2ndvd_c : ¬ 2 ∣ c := by
    intro h2c
    obtain ⟨k, hk⟩ := hc
    omega
  have h2notc : 2 ∉ c.primeFactors := fun h => h2ndvd_c (Nat.dvd_of_mem_primeFactors h)
  have hpf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul h2a0 hc0, Nat.primeFactors_pow 2 (by omega),
      Nat.Prime.primeFactors Nat.prime_two, Finset.singleton_union]
  have hfac2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul h2a0 hc0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2ndvd_c, add_zero]
  rw [hpf, Finset.prod_insert h2notc, hfac2, add_comm 1 (2 ^ a)]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp2 : p ≠ 2 := fun h => h2notc (h ▸ hp)
  have hfacp : (2 ^ a * c).factorization p = c.factorization p := by
    rw [Nat.factorization_mul h2a0 hc0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hp2, zero_add]
  rw [hfacp]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1.H1 := by
  intro c a hc ha5 S
  dsimp only
  intro hbal
  have hu := u_eq_seed_mul_c hc ha5
  refine ⟨hu, ?_⟩
  have hdvd : 2 ^ a + 1 ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    have hrhs : (2 * (2 ^ a * c)) * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
      rw [pow_succ']; ring
    rw [← hrhs, ← hbal, hu, mul_assoc]
    exact dvd_mul_right _ _
  have hodd : Odd (2 ^ a + 1) := by
    obtain ⟨k, hk⟩ := (Nat.even_pow' (by omega : a ≠ 0)).mpr even_two
    exact ⟨k, by omega⟩
  have hcop : Nat.Coprime (2 ^ a + 1) (2 ^ (a + 1)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hodd)
  exact hcop.dvd_of_dvd_mul_left hdvd
