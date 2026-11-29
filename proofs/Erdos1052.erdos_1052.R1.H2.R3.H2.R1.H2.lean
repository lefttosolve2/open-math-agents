import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R1
-- Credit: @ChristFollower873461
-- H2 := ∀ (a : ℕ) (P : Finset ℕ) (e : ℕ → ℕ),     1 ≤ a → (∀ p ∈ P, p.Prime ∧ p ≠ 2) →     (1 + 2 ^ a) * ∏ p ∈ P, (1 + p ^ e p) = 2 ^ (a + 1) * ∏ p ∈ P, p ^ e p →     ∑ p ∈ P, (1 + p ^ e p).factorization 2 = a + 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1.H2 := by
  intro a P e ha hp h
  have nz (p) (h : p ∈ P) := pow_ne_zero (e p) (hp p h).1.ne_zero
  have odd (p) (h : p ∈ P) : (p ^ e p).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact (hp p h).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp p h).1).mp
      (Nat.prime_two.dvd_of_dvd_pow hd)).symm
  have dv := dvd_pow_self 2 (by omega : a ≠ 0)
  have ns (p : ℕ) (_ : p ∈ P) : 1 + p^e p ≠ 0 := by positivity
  have eq := congrArg (fun n : ℕ => n.factorization 2) h
  simpa only [Nat.factorization_mul (by positivity : 1+2^a ≠ 0)
    (Finset.prod_ne_zero_iff.mpr ns),
    Nat.factorization_mul (by positivity : 2^(a+1) ≠ 0) (Finset.prod_ne_zero_iff.mpr nz),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ 1+2^a),
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_prod_apply nz,
    Nat.factorization_prod_apply ns,
    Finset.sum_eq_zero odd, add_zero, zero_add] using eq

