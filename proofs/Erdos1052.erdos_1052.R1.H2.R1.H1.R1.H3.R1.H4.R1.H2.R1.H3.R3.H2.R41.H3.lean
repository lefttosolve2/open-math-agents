import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R3_H2_R41

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3.R3.H2.R41.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3.R3.H2.R41
-- Credit: @emmanuel-atuobi
-- H3 := ∀ n P : ℕ, Erdos1052.IsUnitaryPerfect n → P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) → P ∣ 2 ^ padicValNat 2 n + 1 ∨ ∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r ∧ P ∣ 1 + r ^ n.factorization r

/-!
Proof of Graham's largest prime factor lemma for unitary perfect numbers:
the largest prime factor `P` of `n` divides `2 ^ padicValNat 2 n + 1` or
`1 + r ^ n.factorization r` for some repeated odd prime factor `r` of `n`.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R3_H2_R41.H3 := by
  intro n P hn hP hmax
  have hP_prime : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hP_dvd_n : P ∣ n := Nat.dvd_of_mem_primeFactors hP
  have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp hP).2.2
  have hprod : ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hP_ne_two : P ≠ 2 := by
    intro hP2
    subst hP2
    have hpf_eq : n.primeFactors = {2} := by
      ext q
      simp only [Finset.mem_singleton]
      constructor
      · intro hq
        have hq2 := (Nat.prime_of_mem_primeFactors hq).two_le
        have hqle := hmax q hq
        omega
      · rintro rfl
        exact hP
    rw [hpf_eq, Finset.prod_singleton] at hprod
    have hv_pos : 1 ≤ n.factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd hn0 hP_dvd_n
    have h2dvd : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    omega
  have hP_odd : P % 2 = 1 := hP_prime.eq_two_or_odd.resolve_left hP_ne_two
  have hP_dvd_prod : P ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [hprod]
    exact dvd_mul_of_dvd_right hP_dvd_n 2
  obtain ⟨r, hr, hdvd⟩ := (hP_prime.prime.dvd_finsetProd_iff _).mp hP_dvd_prod
  by_cases hr2 : r = 2
  · left
    subst hr2
    rw [Nat.factorization_def n Nat.prime_two, Nat.add_comm] at hdvd
    exact hdvd
  · right
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_odd : r % 2 = 1 := hr_prime.eq_two_or_odd.resolve_left hr2
    have hr_pos : 1 ≤ n.factorization r :=
      hr_prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hr_ge2 : 2 ≤ n.factorization r := by
      by_contra hlt
      have hr1 : n.factorization r = 1 := by omega
      rw [hr1, pow_one] at hdvd
      have hr_le : r ≤ P := hmax r hr
      by_cases hrP : r = P
      · rw [hrP] at hdvd
        have hP_dvd_one : P ∣ 1 := (Nat.dvd_add_left (dvd_refl P)).mp hdvd
        have hP_le_one : P ≤ 1 := Nat.le_of_dvd Nat.one_pos hP_dvd_one
        have := hP_prime.two_le
        omega
      · have hle : P ≤ 1 + r := Nat.le_of_dvd (by omega) hdvd
        omega
    exact ⟨r, hr, hr2, hr_ge2, hdvd⟩
