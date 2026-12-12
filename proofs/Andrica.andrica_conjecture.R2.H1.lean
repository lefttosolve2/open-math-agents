import OMAReductions.R_Andrica_andrica_conjecture_R2

-- Credit: @ledester. Interval approach after @acse-bq23, first proof by @dogaozden.
-- The finite certificate also covers composite left endpoints.
theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R2.H1 := by
  intro n hn
  let p := n.nth Nat.Prime
  have hp : p < 233 := Nat.nth_lt_of_lt_count
    (hn.trans_le (by decide +kernel : 50 ≤ Nat.count Nat.Prime 233))
  have cover : ∀ a < 233, 2 ≤ a →
      ∃ b ∈ Finset.Ioc a (a + 2 * a.sqrt), Nat.Prime b := by decide +kernel
  obtain ⟨b, hb, prime⟩ := cover p hp (Nat.prime_nth_prime n).two_le
  obtain ⟨lo, hi⟩ := Finset.mem_Ioc.mp hb
  have gap : (n+1).nth Nat.Prime ≤ p + 2 * p.sqrt :=
    le_trans (le_of_not_gt fun h => lo.not_ge (Nat.le_nth_of_lt_nth_succ h prime)) hi
  have bound : ((n+1).nth Nat.Prime : ℝ) ≤ p + 2 * (p.sqrt : ℝ) := by exact_mod_cast gap
  change _ - Real.sqrt p < 1
  rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by positivity)]
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg p), Real.nat_sqrt_le_real_sqrt (a := p)]
