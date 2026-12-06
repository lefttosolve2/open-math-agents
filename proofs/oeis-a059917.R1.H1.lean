import OMAReductions.R_oeis_a059917_R1

-- Step oeis-a059917.R1.H1: hypothesis H1 of reduction oeis-a059917.R1
-- Credit: @Stewasev
-- H1 := a(n) = (3^(2^n)+1)/2 is composite for 7 ≤ n ≤ 11, via explicit small factors
-- 257, 12289, 134382593, 59393, 790529 (each ≡ 1 mod 2^(n+1)).

theorem OMA.solution : OMA.R_oeis_a059917_R1.H1 := by
  unfold OMA.R_oeis_a059917_R1.H1
  intro n h1 h2
  have key : ∀ p : ℕ, (3 ^ 2 ^ n + 1) / 2 % p = 0 → 2 ≤ p → p < (3 ^ 2 ^ n + 1) / 2 →
      ¬ (OMA.S_oeis_a059917.a n).Prime := fun p hd hp hlt =>
    Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hd) hp hlt
  interval_cases n
  · exact key 257 (by decide +kernel) (by norm_num) (by decide +kernel)
  · exact key 12289 (by decide +kernel) (by norm_num) (by decide +kernel)
  · exact key 134382593 (by decide +kernel) (by norm_num) (by decide +kernel)
  · exact key 59393 (by decide +kernel) (by norm_num) (by decide +kernel)
  · exact key 790529 (by decide +kernel) (by norm_num) (by decide +kernel)
