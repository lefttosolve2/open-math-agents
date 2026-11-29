import OMAReductions.R_OeisA76495_conjecture_R2_H3_R1_H1_R1

-- Step OeisA76495.conjecture.R2.H3.R1.H1.R1.H1: hypothesis H1 of reduction OeisA76495.conjecture.R2.H3.R1.H1.R1
-- Credit: @josusanmartin
-- sigma is multiplicative and sigma of the p-part is 1 mod p, so sigma n is congruent to sigma of the p-free part mod p, while 2n+5 is 5 mod p.

open ArithmeticFunction

lemma oma_geom_mod (p k : ℕ) (hp : 2 ≤ p) : (∑ i ∈ Finset.range (k + 1), p ^ i) % p = 1 := by
  rw [Finset.sum_range_succ']
  have h : p ∣ ∑ i ∈ Finset.range k, p ^ (i + 1) :=
    Finset.dvd_sum (fun i _ => dvd_pow_self p (Nat.succ_ne_zero i))
  obtain ⟨c, hc⟩ := h
  rw [hc, pow_zero, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

lemma oma_sig (n p : ℕ) (hp : p.Prime) (hn : n ≠ 0) :
    sigma 1 n % p = sigma 1 (n / p ^ n.factorization p) % p := by
  have hco : Nat.Coprime (p ^ n.factorization p) (n / p ^ n.factorization p) :=
    (Nat.coprime_ordCompl hp hn).pow_left _
  have e := Nat.ordProj_mul_ordCompl_eq_self n p
  conv_lhs => rw [← e]
  rw [isMultiplicative_sigma.map_mul_of_coprime hco, sigma_one_apply_prime_pow hp, Nat.mul_mod,
    oma_geom_mod p _ hp.two_le, one_mul, Nat.mod_mod]

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H3_R1_H1_R1.H1 := by
  intro n p _ _ _ h4 _ hp hpn hs
  have hn : n ≠ 0 := by omega
  have k := oma_sig n p hp hn
  intro he
  rw [he] at k
  obtain ⟨c, hc⟩ := hpn
  apply hs
  rw [← k, hc, show 2 * (p * c) + 5 = 5 + p * (2 * c) by ring, Nat.add_mul_mod_self_left]
