import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1_H1_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R1.H1.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R1.H1.R3
-- Credit: @peva3
-- H1 := ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →     (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) =       (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →     (S.filter (fun p => p % 4 = 3)).card + S.card ≤ a + 1

/-- Comparing the `2`-adic valuation of both sides of the unitary-perfect balance equation
bounds the number of primes `3 mod 4` in `S`: every member contributes at least `1` to the
valuation, and one more when it is `3 mod 4`. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1_H1_R3.H1 := by
  intro c a S hc ha hS hbal
  classical
  have ha0 : 0 < a := by omega
  have hc0 : c ≠ 0 := hc.pos.ne'
  have hc2 : ¬ 2 ∣ c := by obtain ⟨i, hi⟩ := hc; omega
  have h2a : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hb0 : 2 ^ a * c ≠ 0 := mul_ne_zero h2a hc0
  -- no member of `S` is `2`, and every member is an odd prime
  have hS2 : ∀ p ∈ S, p ≠ 2 := by
    intro p hp hp2
    subst hp2
    exact (hS 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha0.ne') c)
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  have hSodd : ∀ p ∈ S, Odd p := fun p hp => (hSprime p hp).odd_of_ne_two (hS2 p hp)
  -- the three products are non-zero
  have hA0 : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have hB0 : (∏ p ∈ S, (1 + p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have hP0 : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hSprime p hp).ne_zero
  -- the valuation of the variable seed product is zero: all its primes are odd
  have hPfac : (∏ p ∈ S, p).factorization 2 = 0 := by
    rw [Nat.factorization_prod_apply fun p hp => (hSprime p hp).ne_zero]
    exact Finset.sum_eq_zero fun p hp => Nat.factorization_eq_zero_of_not_dvd (hSodd p hp).not_two_dvd_nat
  -- the valuation of the right-hand side is exactly `a + 1`
  have hrhs : (2 * (2 ^ a * c) * (∏ p ∈ S, p)).factorization 2 = a + 1 := by
    rw [Nat.factorization_mul (mul_ne_zero (by norm_num) hb0) hP0]
    rw [Nat.factorization_mul (by norm_num : (2 : ℕ) ≠ 0) hb0]
    rw [Nat.factorization_mul h2a hc0]
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply]
    rw [hPfac, Nat.factorization_eq_zero_of_not_dvd hc2]
    rw [Nat.factorization_pow_self Nat.prime_two]
    rw [Nat.Prime.factorization_self Nat.prime_two]
    omega
  -- comparing the two valuations
  have hkey : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)).factorization 2
      + (∏ p ∈ S, (1 + p)).factorization 2 = a + 1 := by
    have hmul := congrArg (fun n : ℕ => n.factorization 2) hbal
    rw [Nat.factorization_mul hA0 hB0, hrhs] at hmul
    exact hmul
  -- every member of `S` contributes at least `1 + [p ≡ 3 mod 4]` to the valuation
  have hbound : (S.filter fun p => p % 4 = 3).card + S.card ≤
      (∏ p ∈ S, (1 + p)).factorization 2 := by
    rw [Nat.factorization_prod_apply fun p _ => by positivity]
    calc (S.filter fun p => p % 4 = 3).card + S.card
        = ∑ p ∈ S, (1 + (if p % 4 = 3 then 1 else 0)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_boole]
          simp [Nat.add_comm]
      _ ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
          apply Finset.sum_le_sum
          intro p hp
          have h2dvd : 2 ∣ 1 + p := by
            obtain ⟨k, hk⟩ := hSodd p hp
            exact ⟨k + 1, by omega⟩
          have h1 : 1 ≤ (1 + p).factorization 2 := by
            have := (Nat.factorization_le_iff_dvd (by norm_num : (2 : ℕ) ^ 1 ≠ 0)
              (by positivity : 1 + p ≠ 0)).mpr (by simpa using h2dvd)
            simpa [Nat.Prime.factorization_self Nat.prime_two] using this 2
          by_cases h4 : p % 4 = 3
          · have h4dvd : 4 ∣ 1 + p := by omega
            have h2' : 2 ≤ (1 + p).factorization 2 := by
              have hf4 : (4 : ℕ).factorization 2 = 2 := by
                have h := Nat.factorization_pow_self Nat.prime_two (n := 2)
                norm_num at h
                exact h
              have := (Nat.factorization_le_iff_dvd (by norm_num : (2 : ℕ) ^ 2 ≠ 0)
                (by positivity : 1 + p ≠ 0)).mpr (by simpa using h4dvd)
              simpa [hf4] using this 2
            simp [h4]
            omega
          · simp [h4]
            omega
  -- conclude
  have hAfac : 0 ≤ (∏ p ∈ (2 ^ a * c).primeFactors,
      (1 + p ^ (2 ^ a * c).factorization p)).factorization 2 := Nat.zero_le _
  omega
