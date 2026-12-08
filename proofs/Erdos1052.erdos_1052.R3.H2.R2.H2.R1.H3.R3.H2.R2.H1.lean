import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H2_R2.H1 := by
  intro n hn hodd
  have hn0 : 0 < n := hn.2
  have hbal := OMA.R_Erdos1052_erdos_1052_R3_H2_R2.ucnt1052_formula n hn
  by_contra hlt
  set v := n.factorization 2
  set m := n / 2 ^ v
  have hmul : 2 ^ v * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hm0 : m ≠ 0 := fun h => hn0.ne (by rwa [h, mul_zero] at hmul)
  have hpf : n.primeFactors = insert 2 m.primeFactors := by
    rw [← hmul, Nat.primeFactors_mul (by positivity) hm0,
      Nat.primeFactors_prime_pow (by omega) Nat.prime_two, Finset.singleton_union]
  have h2n : 2 ∉ m.primeFactors := fun h =>
    Nat.not_dvd_ordCompl Nat.prime_two hn0.ne' (Nat.dvd_of_mem_primeFactors h)
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    (Nat.prod_factorization_eq_prod_primeFactors _).symm.trans (Nat.prod_factorization_pow_eq_self hn0.ne')
  rw [hpf, Finset.prod_insert h2n] at hbal hprod
  have hpe : ∀ p ∈ m.primeFactors, p.Prime ∧ p ≠ 2 ∧ p ≠ 4 ∧ p ≤ p ^ n.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact ⟨hpp, fun h => h2n (h ▸ hp), fun h => by rw [h] at hpp; exact absurd hpp (by decide),
      Nat.le_self_pow (hpp.factorization_pos_of_dvd hn0.ne'
        (Nat.dvd_of_mem_primeFactors (hpf ▸ Finset.mem_insert_of_mem hp))).ne' p⟩
  have hbound : 5 * ∏ p ∈ m.primeFactors, (1 + p ^ n.factorization p) ≤
      8 * ∏ p ∈ m.primeFactors, p ^ n.factorization p := by
    have hc : m.primeFactors.card = 0 ∨ m.primeFactors.card = 1 ∨ m.primeFactors.card = 2 := by omega
    rcases hc with h0 | h1 | h2
    · rw [Finset.card_eq_zero.1 h0]; simp
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h1
      obtain ⟨hpp, hne2, -, hle⟩ := hpe p (hp ▸ Finset.mem_singleton_self p)
      have := hpp.two_le
      rw [hp, Finset.prod_singleton, Finset.prod_singleton]; omega
    · obtain ⟨p, q, hpq, hp⟩ := Finset.card_eq_two.1 h2
      obtain ⟨hpp, hp2, hp4, hple⟩ := hpe p (by rw [hp]; simp)
      obtain ⟨hqp, hq2, hq4, hqle⟩ := hpe q (by rw [hp]; simp)
      have := hpp.two_le; have := hqp.two_le
      rw [hp, Finset.prod_pair hpq, Finset.prod_pair hpq]
      rcases show (3 ≤ p ∧ 5 ≤ q) ∨ (5 ≤ p ∧ 3 ≤ q) by omega with ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith
  have h8 : 2 ^ 3 ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) (by omega)
  have h2b : 8 * (1 + 2 ^ v) ≤ 9 * 2 ^ v := by omega
  have hkey := Nat.mul_le_mul h2b hbound
  nlinarith
