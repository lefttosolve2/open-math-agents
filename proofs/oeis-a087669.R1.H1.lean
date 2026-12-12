import OMAReductions.R_oeis_a087669_R1

/-!
The early orbit formula was observed by @thejaytang in desk note #776695.
While a required power of two is missing, the multiplier of the initial
numerator is a power of two smaller than the denominator. The next quotient
is therefore exactly twice that multiplier, so its exponent goes from j to
2j + 1. Once the required divisor occurs it persists at every later step.
-/

namespace A087669Twos

lemma before_cancellation (n e : ℕ) (hn : 0 < n) (he : 2 ^ e ∣ n) (k : ℕ)
    (hmiss : ¬ 2 ^ e ∣ (fun a : ℕ => a * (a / n))^[k] (2 * n + 1)) :
    ∃ j : ℕ, j < e ∧ j + 1 = 2 ^ k ∧
      (fun a : ℕ => a * (a / n))^[k] (2 * n + 1) = 2 ^ j * (2 * n + 1) := by
  induction k with
  | zero =>
    have hpos : e ≠ 0 := by
      intro hz
      subst e
      exact hmiss (by simp)
    exact ⟨0, by omega, by simp, by simp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hmiss ⊢
    have hprev : ¬ 2 ^ e ∣ (fun a : ℕ => a * (a / n))^[k] (2 * n + 1) :=
      fun h => hmiss (dvd_mul_of_dvd_left h _)
    obtain ⟨j, hje, hjk, hval⟩ := ih hprev
    have hsmall : 2 ^ j < n :=
      lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < 2) hje) (Nat.le_of_dvd hn he)
    have hquot : 2 ^ j * (2 * n + 1) / n = 2 * 2 ^ j := by
      rw [show 2 ^ j * (2 * n + 1) = 2 ^ j + n * (2 * 2 ^ j) by ring,
        Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hsmall, zero_add]
    have hnext : 2 ^ j * (2 * n + 1) * (2 ^ j * (2 * n + 1) / n) =
        2 ^ (j + j + 1) * (2 * n + 1) := by
      rw [hquot, pow_succ, pow_add]
      ring
    rw [hval, hnext] at hmiss ⊢
    refine ⟨j + j + 1, ?_, ?_, rfl⟩
    · by_contra! hle
      exact hmiss (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hle) _)
    · rw [pow_succ, ← hjk]
      omega

theorem early_twos : OMA.R_oeis_a087669_R1.H1 := by
  intro n e k hn he hk
  by_contra hmiss
  obtain ⟨j, hje, hjk, _⟩ := before_cancellation n e hn he k hmiss
  omega

/-- In particular, the rational orbit for every power-of-two denominator
is integral by the first step k with 2^k > e, where the denominator is 2^e. -/
theorem power_of_two_start (e k : ℕ) (hk : e < 2 ^ k) :
    (OMA.S_oeis_a087669.f^[k] ((2 * (2 : ℚ) ^ e + 1) / 2 ^ e)).den = 1 := by
  have hn : 0 < (2 : ℕ) ^ e := Nat.pow_pos (by decide)
  obtain ⟨q, hq⟩ := early_twos (2 ^ e) e k hn (dvd_refl _) hk
  have hne : (((2 : ℕ) ^ e : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hstart : (2 * (2 : ℚ) ^ e + 1) / 2 ^ e =
      ((2 * 2 ^ e + 1 : ℕ) : ℚ) / ((2 ^ e : ℕ) : ℚ) := by push_cast; rfl
  rw [hstart, OMA.R_oeis_a087669_R1.track, hq, Nat.cast_mul,
    mul_div_cancel_left₀ _ hne, Rat.den_natCast]

end A087669Twos

theorem OMA.solution : OMA.R_oeis_a087669_R1.H1 :=
  A087669Twos.early_twos
