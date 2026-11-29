import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H1.R1.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H1.R1.H2.R2
-- Credit: @Hee-San

theorem u_eq_aux (a c : ℕ) (hc : Odd c) (ha : 0 < a) :
    ∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)
      = (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
  have hc0 : c ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hc)
  have h2c : ¬ 2 ∣ c := Odd.not_two_dvd_nat hc
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hpf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul (by positivity) hc0, Nat.primeFactors_prime_pow (by omega) Nat.prime_two]
    rfl
  have hf : (2 ^ a * c).factorization = Finsupp.single 2 a + c.factorization := by
    rw [Nat.factorization_mul (by positivity) hc0, Nat.Prime.factorization_pow Nat.prime_two]
  rw [hpf, Finset.prod_insert h2, hf]
  congr 1
  · simp [Nat.factorization_eq_zero_of_not_dvd h2c]
  · refine Finset.prod_congr rfl fun q hq => ?_
    have hq2 : q ≠ 2 := fun h => h2 (h ▸ hq)
    simp [Ne.symm hq2]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R2.H1 := by
  intro c hc hpow hcard h225 hle a S b u ha5 hS4 hSsub hSprime heq hbal
  have hu : u = (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
    u_eq_aux a c hc (by omega)
  have hb : b = 2 ^ a * c := rfl
  rw [hu, hb] at heq
  have hX : ∏ p ∈ S, p ≤ ∏ p ∈ S, (1 + p) :=
    Finset.prod_le_prod' fun i _ => by omega
  have hY : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hSprime p hp).1.pos
  have hc0 : 0 < c := hc.pos
  set P := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  set X := ∏ p ∈ S, (1 + p)
  set Y := ∏ p ∈ S, p
  set t := 2 ^ a
  have h1 : (1 + t) * (2 * c) * Y ≤ (1 + t) * P * X :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hle) hX
  have h3 : 0 < c * Y := Nat.mul_pos hc0 hY
  nlinarith
