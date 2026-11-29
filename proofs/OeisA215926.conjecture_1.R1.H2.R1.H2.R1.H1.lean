import OMAReductions.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R1

-- Step OeisA215926.conjecture_1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA215926.conjecture_1.R1.H2.R1.H2.R1
-- Credit: @josusanmartin
-- Mod q the sigma of the q-part is 1, so the equation forces q to divide 1 + (2 ^ (a + 1) - 1) sigma of the q-free part, contradicting the hypothesis.

lemma oma_geom (p e : ℕ) : (∑ k ∈ Finset.range (e + 1), p ^ k) % p = 1 % p := by
  rw [Finset.sum_range_succ']
  have h : ∑ i ∈ Finset.range e, p ^ (i + 1) = p * ∑ i ∈ Finset.range e, p ^ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [h, pow_zero, Nat.mul_add_mod]

lemma oma_sig (n p : ℕ) (hp : p.Prime) (hn : n ≠ 0) :
    ArithmeticFunction.sigma 1 n % p = ArithmeticFunction.sigma 1 (n / p ^ n.factorization p) % p := by
  have hsplit : n = p ^ n.factorization p * (n / p ^ n.factorization p) :=
    (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
  have hcop : Nat.Coprime (p ^ n.factorization p) (n / p ^ n.factorization p) :=
    Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hp hn)
  conv_lhs => rw [hsplit]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    ArithmeticFunction.sigma_one_apply_prime_pow hp, Nat.mul_mod, oma_geom,
    Nat.one_mod_eq_one.mpr (Nat.Prime.one_lt hp).ne', one_mul, Nat.mod_mod]

theorem OMA.solution : OMA.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R1.H1 := by
  intro a m q _ hm _ _ _ hq hqm hnd heq
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (Nat.not_odd_zero hm)
  apply hnd
  apply Nat.dvd_of_mod_eq_zero
  have hc : (1 + (2 ^ (a + 1) - 1) * ArithmeticFunction.sigma 1 m) % q =
      (1 + (2 ^ (a + 1) - 1) * ArithmeticFunction.sigma 1 (m / q ^ m.factorization q)) % q :=
    Nat.ModEq.add_left 1 (Nat.ModEq.mul_left _ (oma_sig m q hq hm0))
  rw [← hc, heq]
  exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hqm _)
