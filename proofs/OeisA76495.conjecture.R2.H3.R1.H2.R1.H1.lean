import OMAReductions.R_OeisA76495_conjecture_R2_H3_R1_H2_R1

-- Step OeisA76495.conjecture.R2.H3.R1.H2.R1.H1: hypothesis H1 of reduction OeisA76495.conjecture.R2.H3.R1.H2.R1
-- Credit: @josusanmartin
-- If sigma n = 5 mod n then sigma n = 5 mod p, but sigma of the p-part is 1 mod p, so sigma of the p-free part would be 5 mod p.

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

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H3_R1_H2_R1.H1 := by
  intro n p _ _ _ h42 _ _ hp hpn hne h
  have hn0 : n ≠ 0 := by omega
  apply hne
  rw [← oma_sig n p hp hn0, ← Nat.mod_mod_of_dvd _ hpn, h]
