import OMAReductions.R_mo_65487_R2

-- Step mo-65487.R2.H1
-- Credit: @shingokmg
-- Method: s = p^k with p an odd prime. With X = p^(2k) and S = σ(X) = Σ_{j ≤ 2k} p^j we have
-- S·(p-1) = p·X - 1, so 2S = 3(X+1) would give X·(p-3) + 3p - 1 = 0, impossible for p ≥ 3.

open ArithmeticFunction

theorem OMA.solution : OMA.R_mo_65487_R2.H1 := by
  intro s hs hcard h
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_iff_card_primeFactors_eq_one.mpr hcard)
  have hp' : p.Prime := hp.nat_prime
  have hp3 : 3 ≤ p := by
    rcases hp'.eq_two_or_odd' with h2 | hodd
    · subst h2
      exact absurd hs (Nat.not_odd_iff_even.mpr ((Nat.even_pow' hk.ne').mpr even_two))
    · have := hp'.two_le
      rcases hodd with ⟨t, ht⟩
      omega
  rw [← pow_mul, sigma_one_apply_prime_pow hp'] at h
  have hgeom : ((∑ j ∈ Finset.range (k * 2 + 1), (p : ℤ) ^ j)) * ((p : ℤ) - 1) =
      (p : ℤ) ^ (k * 2 + 1) - 1 := geom_sum_mul _ _
  have hz : (2 : ℤ) * (∑ j ∈ Finset.range (k * 2 + 1), (p : ℤ) ^ j) =
      3 * ((p : ℤ) ^ (k * 2) + 1) := by exact_mod_cast h
  rw [pow_succ] at hgeom
  have hX : (0 : ℤ) ≤ (p : ℤ) ^ (k * 2) := by positivity
  have hp3' : (3 : ℤ) ≤ p := by exact_mod_cast hp3
  nlinarith
