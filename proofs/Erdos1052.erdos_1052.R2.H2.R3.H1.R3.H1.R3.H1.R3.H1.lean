import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H1_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R3.H1.R3.H1
-- Credit: @trnorga

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H1_R3.H1 := by
  intro c hc _ a S b u ha hS h
  have hb2 : 2 ∣ b := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c
  have hodd : ∀ t ∈ S, t % 2 = 1 := fun t ht => by
    rcases (hS t ht).1.eq_two_or_odd with h2 | h2
    · exact absurd (h2 ▸ hb2) (hS t ht).2
    · exact h2
  have hsum : ∑ t ∈ S, (1 + t).factorization 2 ≤ a + 1 := by
    have hd : 2 ^ (∑ t ∈ S, (1 + t).factorization 2) ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine (Finset.prod_dvd_prod_of_dvd _ _ fun t _ => Nat.ordProj_dvd (1 + t) 2).trans
        (Dvd.intro_left u ?_)
      rw [h]; simp only [b]; ring
    have hco : Nat.Coprime (2 ^ (∑ t ∈ S, (1 + t).factorization 2)) (c * ∏ p ∈ S, p) := by
      refine Nat.Coprime.pow_left _ (Nat.Coprime.mul_right ((Nat.coprime_two_left).2 hc) ?_)
      exact Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes Nat.prime_two (hS p hp).1).2 (fun e => (hS p hp).2 (e ▸ hb2))
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 (hco.dvd_of_dvd_mul_right hd)
  refine le_trans ?_ hsum
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun t ht => ?_
  have := hodd t ht
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).1 (by omega)
