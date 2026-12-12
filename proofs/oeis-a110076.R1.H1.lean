import OMAReductions.R_oeis_a110076_R1

-- Shortens @jhkchan's proof (PR #245732). Both witnesses have the factor 499.
open ArithmeticFunction OMA.S_oeis_a110076

theorem OMA.solution : OMA.R_oeis_a110076_R1.H1 := by
  intro n hn hm
  obtain ⟨p, hp, hc, e⟩ : ∃ p : ℕ, p.Prime ∧ p.Coprime 499 ∧ (1 + p) * 500 = 10 ^ n := by
    interval_cases n
    · exact ⟨19, by decide⟩
    · exact ⟨199, by decide +kernel⟩
  unfold a
  refine lt_of_lt_of_le (Nat.mul_pos hp.pos (by decide : 0 < 499))
    (Nat.le_findGreatest (by omega) ?_)
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, sigma_one_apply, sigma_one_apply,
    hp.divisors, (show Nat.Prime 499 by decide +kernel).divisors]
  simpa [Ne.symm hp.ne_one] using e
