import OMAReductions.R_oeis_a357678_R1_H2_R1

private def sqMod10 (p : ℕ) : ℕ → ℕ
  | 0 => 10 % p
  | k + 1 => (sqMod10 p k) ^ 2 % p

private lemma sqMod10_spec (p k : ℕ) :
    ((sqMod10 p k : ℕ) : ZMod p) = ((10 : ℕ) : ZMod p) ^ (2 ^ k : ℕ) := by
  induction k with
  | zero => simp [sqMod10]
  | succ k ih =>
    change (((sqMod10 p k) ^ 2 % p : ℕ) : ZMod p) = _
    rw [ZMod.natCast_mod, Nat.cast_pow, ih, pow_succ (2 : ℕ), pow_mul]

private lemma not_prime_gfn10 {k p : ℕ} (hp1 : 1 < p)
    (hsq : sqMod10 p k = p - 1) (hbound : p < 10 ^ (2 ^ k) + 1) :
    ¬ (10 ^ (2 ^ k) + 1).Prime := by
  have hdvd : p ∣ 10 ^ (2 ^ k) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, ← sqMod10_spec, hsq]
    have h1 : 1 ≤ p := by omega
    rw [Nat.cast_sub h1, Nat.cast_one, sub_add_cancel, ZMod.natCast_self]
  exact Nat.not_prime_of_dvd_of_lt hdvd hp1 hbound

private lemma bound_of_ge6 {k p : ℕ} (hk : 6 ≤ k) (hp : p < 10 ^ 40) :
    p < 10 ^ (2 ^ k) + 1 := by
  have h1 : 40 ≤ 2 ^ k := by
    have h2 : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have h3 : 10 ^ 40 ≤ 10 ^ (2 ^ k) := Nat.pow_le_pow_right (by norm_num) h1
  omega

theorem OMA.solution : OMA.R_oeis_a357678_R1_H2_R1.H1 := by
  intro k hlo hhi
  interval_cases k
  · exact not_prime_gfn10 (p := 73) (by norm_num) (by decide) (by norm_num)
  · exact not_prime_gfn10 (p := 17) (by norm_num) (by decide) (by norm_num)
  · exact not_prime_gfn10 (p := 353) (by norm_num) (by decide) (by norm_num)
  · exact not_prime_gfn10 (p := 19841) (by norm_num) (by decide) (by norm_num)
  · exact not_prime_gfn10 (p := 1265011073) (by norm_num) (by decide) (bound_of_ge6 (by omega) (by norm_num))
  · exact not_prime_gfn10 (p := 257) (by norm_num) (by decide) (bound_of_ge6 (by omega) (by norm_num))
  · exact not_prime_gfn10 (p := 10753) (by norm_num) (by decide) (bound_of_ge6 (by omega) (by norm_num))
  · exact not_prime_gfn10 (p := 1514497) (by norm_num) (by decide) (bound_of_ge6 (by omega) (by norm_num))
  · exact not_prime_gfn10 (p := 1856104284667693057) (by norm_num) (by decide) (bound_of_ge6 (by omega) (by norm_num))
  · exact not_prime_gfn10 (p := 106907803649) (by norm_num) (by decide) (bound_of_ge6 (by omega) (by norm_num))
  · exact not_prime_gfn10 (p := 458924033) (by norm_num) (by decide) (bound_of_ge6 (by omega) (by norm_num))
  · exact not_prime_gfn10 (p := 3635898263938497962802538435084289) (by norm_num) (by decide) (bound_of_ge6 (by omega) (by norm_num))
  · exact not_prime_gfn10 (p := 1702047085242613845984907230501142529) (by norm_num) (by decide) (bound_of_ge6 (by omega) (by norm_num))
  · exact not_prime_gfn10 (p := 65537) (by norm_num) (by decide) (bound_of_ge6 (by omega) (by norm_num))
  · exact not_prime_gfn10 (p := 8257537) (by norm_num) (by decide) (bound_of_ge6 (by omega) (by norm_num))
  · exact not_prime_gfn10 (p := 175636481) (by norm_num) (by decide) (bound_of_ge6 (by omega) (by norm_num))
  · exact not_prime_gfn10 (p := 639631361) (by norm_num) (by decide) (bound_of_ge6 (by omega) (by norm_num))
  · exact not_prime_gfn10 (p := 70254593) (by norm_num) (by decide) (bound_of_ge6 (by omega) (by norm_num))
  · exact not_prime_gfn10 (p := 167772161) (by norm_num) (by decide) (bound_of_ge6 (by omega) (by norm_num))
