import OMAReductions.R_oeis_a356275_R1_H2_R1

-- Credit: @JoakimMunkhammar
-- uses note #1359938
-- The cancellation argument was also outlined by @pankajarm in desk note #1359938.

private theorem dvd_pow_of_factorization_bounds {a b c k : ℕ} (ha : 1 < a) (hb : b ≠ 0)
    (hc : c ≠ 0) (h : ∀ p q : ℕ, a.factorization p * b.factorization q ≤
      (a^k).factorization p * c.factorization q) : b ∣ c^k := by
  obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
  have hpos := hp.factorization_pos_of_dvd (show a ≠ 0 by omega) hpa
  apply (Nat.factorization_le_iff_dvd hb (pow_ne_zero _ hc)).mp
  intro q
  specialize h p q
  simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h ⊢
  exact Nat.le_of_mul_le_mul_left (by simpa only [mul_assoc, mul_left_comm, mul_comm] using h) hpos

theorem OMA.solution : OMA.R_oeis_a356275_R1_H2_R1.H1 := by
  intro a ha b heq _ _ hb3 _ hNotDvd _ _ hBounds
  have hb : b ≠ 0 := by
    intro hz
    exact (by decide : ¬ Nat.Coprime 0 3) (hz ▸ hb3)
  apply hNotDvd
  apply dvd_pow_of_factorization_bounds (lt_trans (by decide : 1 < 10000) ha) hb (Nat.succ_ne_zero (3*a))
  simpa only [heq] using hBounds
