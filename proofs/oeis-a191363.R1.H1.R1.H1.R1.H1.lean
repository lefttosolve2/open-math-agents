import OMAReductions.R_oeis_a191363_R1_H1_R1_H1_R1

-- Step oeis-a191363.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a191363.R1.H1.R1.H1.R1
-- Credit: @josusanmartin
-- sigma is multiplicative and sigma of the p-part is 1 mod p, so sigma n + 2 is congruent mod p to sigma of the p-free part plus 2, while 2n is 0 mod p.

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

theorem OMA.solution : OMA.R_oeis_a191363_R1_H1_R1_H1_R1.H1 := by
  intro n p h1 _ _ _ _ hp hpn hs he
  have hn : n ≠ 0 := by omega
  have k := oma_sig n p hp hn
  apply hs
  obtain ⟨c, hc⟩ := hpn
  rw [Nat.add_mod, ← k, ← Nat.add_mod, he, hc, show 2 * (p * c) = p * (2 * c) by ring, Nat.mul_mod_right]
