import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1.H1 := by
  apply (Set.finite_singleton 6).subset
  rintro a ⟨h5, S, -, -, hS, hE⟩
  have h0 : a ≠ 0 := by omega
  have h2 : (2 : ℕ) ^ a ≠ 0 := by positivity
  have h9 : (9 : ℕ) = 3 ^ 2 := rfl
  have hp : (2 ^ a * 9).primeFactors = {2, 3} := by
    rw [Nat.primeFactors_mul h2 (by decide), Nat.primeFactors_prime_pow h0 Nat.prime_two, h9,
      Nat.primeFactors_prime_pow (by decide) Nat.prime_three]; rfl
  have hf : (2 ^ a * 9).factorization = Finsupp.single 2 a + Finsupp.single 3 2 := by
    rw [Nat.factorization_mul h2 (by decide), h9,
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
  rw [hp, Finset.prod_pair (by decide), hf] at hE
  simp only [Finsupp.add_apply, Finsupp.single_apply, Nat.reduceEqDiff,
    ite_true, ite_false, add_zero, zero_add] at hE
  have h5S : 5 ∈ S := by
    have h5p : Nat.Prime 5 := by decide
    have hd : 5 ∣ 2 * (2 ^ a * 9) * ∏ p ∈ S, p :=
      hE ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ⟨2, rfl⟩ _) _
    norm_num [h5p.dvd_mul, h5p.prime.dvd_pow_iff_dvd h0] at hd
    obtain ⟨p, hp, h⟩ := (Prime.dvd_finsetProd_iff h5p.prime _).mp hd
    exact (Nat.prime_dvd_prime_iff_eq h5p (hS p hp).1).1 h ▸ hp
  set T := S.erase 5
  have h3 : 3 ∉ T := fun h => (hS 3 (Finset.mem_of_mem_erase h)).2 (dvd_mul_of_dvd_right ⟨3, rfl⟩ _)
  have hP : ∀ p ∈ insert 3 T, p.Prime ∧ p ≠ 2 := by
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact ⟨Nat.prime_three, by decide⟩
    · have := hS p (Finset.mem_of_mem_erase hp)
      exact ⟨this.1, by rintro rfl; exact this.2 (dvd_mul_of_dvd_left (dvd_pow_self 2 h0) 9)⟩
  rw [← Finset.mul_prod_erase S _ h5S, ← Finset.mul_prod_erase S _ h5S] at hE
  simp only [add_comm 1] at hE
  have E : (2 ^ a + 1) * ∏ p ∈ insert 3 T, (p + 1) = 2 ^ (a + 1) * ∏ p ∈ insert 3 T, p := by
    rw [Finset.prod_insert h3, Finset.prod_insert h3, pow_succ]
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 15)
    convert hE using 1 <;> ring
  rcases OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052.core hP E (by omega) with
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> first | omega | rfl
