import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1

-- Step OeisA215926.conjecture_1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction OeisA215926.conjecture_1.R1.H1.R1.H2.R1
-- Credit: @josusanmartin
-- Sigma is multiplicative and sigma of a prime power is 1 mod p, so 1 + sigma n = 2n with p dividing n forces sigma of the p-free part plus 1 to vanish mod p.

open ArithmeticFunction

lemma oma_sig_pp (p a : ℕ) (hp : p.Prime) : sigma 1 (p ^ a) % p = 1 % p := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 : sigma 1 (p ^ (a + 1)) = sigma 1 (p ^ a) + p ^ (a + 1) := by
      rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, Finset.sum_range_succ]
    rw [h1, Nat.add_mod, ih, pow_succ, Nat.mul_mod_left, add_zero, Nat.mod_mod]

lemma oma_sig_mul (p a m : ℕ) (hp : p.Prime) (hc : Nat.Coprime p m) :
    sigma 1 (p ^ a * m) % p = sigma 1 m % p := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.pow_left a hc), Nat.mul_mod,
    oma_sig_pp p a hp, ← Nat.mul_mod, one_mul]

lemma oma_sig_ord (n p : ℕ) (hp : p.Prime) (hn : n ≠ 0) :
    sigma 1 n % p = sigma 1 (n / p ^ n.factorization p) % p := by
  have h := oma_sig_mul p (n.factorization p) (n / p ^ n.factorization p) hp (Nat.coprime_ordCompl hp hn)
  rwa [Nat.ordProj_mul_ordCompl_eq_self n p] at h

theorem OMA.solution : OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1.H1 := by
  intro n p hodd _ _ hp hdvd hne heq
  have hn : n ≠ 0 := by rintro rfl; exact absurd hodd (by decide)
  apply hne
  have h2 : (1 + sigma 1 n) % p = 0 := by
    rw [heq]; exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left hdvd 2)
  rw [Nat.add_mod, ← oma_sig_ord n p hp hn, ← Nat.add_mod, add_comm]
  exact h2
