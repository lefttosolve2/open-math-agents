import OMAReductions.R_oeis_a309132_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a309132_R1_H2_R1.H1 := by
  intro k p _ hp hpd
  have frac : ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime) →
      ∃ a : ℤ, (∑ q ∈ T, (1 : ℚ) / q) * ((∏ q ∈ T, q : ℕ) : ℚ) = a := by
    intro T hT
    refine ⟨∑ q ∈ T, ((∏ r ∈ T.erase q, r : ℕ) : ℤ), ?_⟩
    rw [Finset.sum_mul, Int.cast_sum]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    have h0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hT q hq).ne_zero
    rw [← Finset.mul_prod_erase T (fun r => r) hq, Nat.cast_mul, Int.cast_natCast,
      one_div, inv_mul_cancel_left₀ h0]
  have dend : ∀ (x : ℚ) (D : ℕ) (a : ℤ), D ≠ 0 → x * (D : ℚ) = a → x.den ∣ D := by
    intro x D a hD h
    have hD' : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD
    have : x = Rat.divInt a (D : ℤ) := by
      rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff hD']
      exact h
    have h2 := Rat.den_dvd a (D : ℤ)
    rw [← this] at h2
    exact Int.natCast_dvd_natCast.mp h2
  have prodne : ∀ (T : Finset ℕ), (∀ q ∈ T, q.Prime) → (∏ q ∈ T, q) ≠ 0 := by
    intro T hT
    exact Finset.prod_ne_zero_iff.mpr (fun q hq => (hT q hq).ne_zero)
  have notdvd : ∀ (p : ℕ), p.Prime → ∀ (T : Finset ℕ), (∀ q ∈ T, q.Prime) → p ∉ T →
      ¬ p ∣ ∏ q ∈ T, q := by
    intro p hp T hT hpT h
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finset_prod_iff hp.prime _).mp h
    rw [(Nat.prime_dvd_prime_iff_eq hp (hT q hq)).mp hpq] at hpT
    exact hpT hq
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  let S := (Finset.range (2 * k + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * k)
  have hS : ∀ q ∈ S, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2.1
  have hB : bernoulli (2 * k) = (z : ℚ) - ∑ q ∈ S, (1 : ℚ) / q := by
    rw [hz]
    simp only [S]
    ring
  have mem : p ∈ S := by
    by_contra hmem
    obtain ⟨a, ha⟩ := frac S hS
    have h : bernoulli (2 * k) * ((∏ q ∈ S, q : ℕ) : ℚ) =
        ((z * ((∏ q ∈ S, q : ℕ) : ℤ) - a : ℤ) : ℚ) := by
      rw [hB, sub_mul, ha, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    exact notdvd p hp S hS hmem (hpd.trans (dend _ _ _ (prodne S hS) h))
  exact (Finset.mem_filter.mp mem).2.2
