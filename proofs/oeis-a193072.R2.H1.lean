import OMAReductions.R_oeis_a193072_R2

open OMA.S_oeis_a193072 Finset ArithmeticFunction

private theorem prime_not_dvd_sigma_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ¬ p ∣ sigma 1 (p ^ k) := by
  rw [sigma_apply_prime_pow hp, sum_range_succ']
  simp only [mul_one, pow_zero]
  have hd : p ∣ ∑ j ∈ range k, p ^ (j + 1) := by
    apply Finset.dvd_sum
    intro j _
    rw [pow_succ]
    exact dvd_mul_left p (p ^ j)
  exact fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr h)

theorem OMA.solution : OMA.R_oeis_a193072_R2.H1 := by
  intro N h
  obtain ⟨hodd, hprime, hgt, hcomp⟩ := h
  have hN : 1 < N := by
    by_contra! hN
    interval_cases N <;> norm_num at *
  refine ⟨hN, ?_⟩
  intro hpow
  obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff _).mp hpow
  rw [← pow_mul] at hprime hcomp
  have hn := prime_not_dvd_sigma_pow hp (k * 2)
  have hg : (sigma 1 (p ^ (k * 2))).gcd (p ^ (k * 2)) = 1 := by
    exact Nat.Coprime.pow_right _ ((hp.coprime_iff_not_dvd.mpr hn).symm)
  rw [hg, Nat.div_one] at hprime
  exact hcomp hprime
