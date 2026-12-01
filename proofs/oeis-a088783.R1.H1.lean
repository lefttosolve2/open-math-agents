import OMAReductions.R_oeis_a088783_R1

-- Step oeis-a088783.R1.H1: hypothesis H1 of reduction oeis-a088783.R1
-- Credit: @LK46DPA
-- H1 := ∀ k : ℕ, 1 ≤ k → (k % 2 = 1 ∨ k % 5 = 0 ∨ k % 3 = 2 ∨ k % 20 = 18) → ¬ Nat.Prime (10 * 185 ^ k + 1)

private lemma not_prime_of_covering {k p T r : ℕ} (hk : 1 ≤ k) (hp1 : 1 < p) (hp41 : p ≤ 41)
    (hT : (185 : ZMod p) ^ T = 1) (hkr : k % T = r)
    (hz : (10 : ZMod p) * (185 : ZMod p) ^ r + 1 = 0) :
    ¬ Nat.Prime (10 * 185 ^ k + 1) := by
  intro hp
  have hpow : (185 : ZMod p) ^ k = (185 : ZMod p) ^ r := by
    conv_lhs => rw [← Nat.div_add_mod k T, pow_add, pow_mul, hT, one_pow, one_mul, hkr]
  have hz_k : ((10 * 185 ^ k + 1 : ℕ) : ZMod p) = 0 := by
    push_cast
    rw [hpow]
    exact hz
  have hdvd : p ∣ 10 * 185 ^ k + 1 := (ZMod.natCast_eq_zero_iff _ p).mp hz_k
  have hbig : 41 < 10 * 185 ^ k + 1 := by
    have : 185 ≤ 185 ^ k := Nat.le_self_pow (by omega) 185
    omega
  rcases hp.eq_one_or_self_of_dvd p hdvd with rfl | hEq <;> omega

theorem OMA.solution : OMA.R_oeis_a088783_R1.H1 := by
  intro k hk hcases
  rcases hcases with h2 | h5 | h3 | h20
  · exact not_prime_of_covering hk (by decide) (by decide) (p := 3) (T := 2) (r := 1)
      (by decide) h2 (by decide)
  · exact not_prime_of_covering hk (by decide) (by decide) (p := 11) (T := 5) (r := 0)
      (by decide) h5 (by decide)
  · exact not_prime_of_covering hk (by decide) (by decide) (p := 13) (T := 3) (r := 2)
      (by decide) h3 (by decide)
  · exact not_prime_of_covering hk (by decide) (by decide) (p := 41) (T := 20) (r := 18)
      (by decide) h20 (by decide)
