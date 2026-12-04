import OMAStatements.S_arxiv_2101_01879

-- Problem: An introduction to Eisenstein measures (p-integrality of zeta(1-k)/2)
-- Upstream: formal-conjectures statements/arxiv-2101.01879.lean:0 (declaration OMA.S_arxiv_2101_01879.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- zeta(1-k) = -B_k / k for even k, so the value is r = -B_k / (2k). By von Staudt-Clausen (Mathlib),
-- B_k plus the sum of 1/q over the primes q with (q-1) | k is an integer, and p is not one of those q.
-- With D the product of those q, r = N / (2 k D) for an integer N, so r.den divides 2 k D, and p divides
-- neither 2 (else p - 1 = 1 divides k), nor k, nor D.

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_01879.main := by
  intro p hp k hk4 hkeven hpk hpk'
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := by
    obtain ⟨j, hj⟩ := hkeven
    exact ⟨j, by omega⟩
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen j
  set F := (Finset.range (2 * j + 2)).filter fun q => q.Prime ∧ (q - 1) ∣ 2 * j with hF
  have hSD : ∃ m : ℕ, (∑ q ∈ F, (1 : ℚ) / q) * ((∏ q ∈ F, q : ℕ) : ℚ) = m := by
    refine ⟨∑ q ∈ F, ∏ x ∈ F.erase q, x, ?_⟩
    rw [Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq0 : (q : ℚ) ≠ 0 := by
      have := (Finset.mem_filter.mp hq).2.1.pos
      positivity
    rw [← Finset.mul_prod_erase F (fun x => (x : ℚ)) hq]
    field_simp
  obtain ⟨m, hm⟩ := hSD
  have hD0 : ((∏ q ∈ F, q : ℕ) : ℚ) ≠ 0 := by
    have : 0 < ∏ q ∈ F, q := Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.1.pos
    positivity
  have hj0 : ((2 * j : ℕ) : ℚ) ≠ 0 := by
    have : 0 < 2 * j := by omega
    positivity
  refine ⟨-(bernoulli (2 * j)) / (2 * ((2 * j : ℕ) : ℚ)), ?_, ?_⟩
  · have hB : bernoulli (2 * j) = z - ∑ q ∈ F, (1 : ℚ) / q := by
      rw [hz]
      ring
    have hr : (-(bernoulli (2 * j)) / (2 * ((2 * j : ℕ) : ℚ))) =
        (((m : ℤ) - z * ((∏ q ∈ F, q : ℕ) : ℤ) : ℤ) : ℚ) /
          (((2 * (2 * j) * ∏ q ∈ F, q : ℕ) : ℤ) : ℚ) := by
      have hden1 : (2 * ((2 * j : ℕ) : ℚ)) ≠ 0 := mul_ne_zero two_ne_zero hj0
      have hden2 : ((((2 * (2 * j) * ∏ q ∈ F, q : ℕ) : ℤ) : ℚ)) ≠ 0 := by
        have h3 : ((2 * (2 * j) * ∏ q ∈ F, q : ℕ) : ℚ) ≠ 0 := by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
          exact mul_ne_zero hden1 hD0
        exact_mod_cast h3
      rw [div_eq_div_iff hden1 hden2, hB]
      push_cast
      push_cast at hm
      linear_combination (2 * (2 * (j : ℚ))) * hm
    intro hdvd
    have h1 : ((-(bernoulli (2 * j)) / (2 * ((2 * j : ℕ) : ℚ))).den : ℤ) ∣
        ((2 * (2 * j) * ∏ q ∈ F, q : ℕ) : ℤ) := by
      rw [hr, ← Rat.divInt_eq_div]
      exact Rat.den_dvd _ _
    have h2 : p ∣ 2 * (2 * j) * ∏ q ∈ F, q := by
      exact_mod_cast (Int.natCast_dvd_natCast.mpr hdvd).trans h1
    rcases hp.dvd_mul.mp h2 with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · have h2' : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
        subst h2'
        exact hpk (by simp)
      · exact hpk' h
    · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
      have hq' := Finset.mem_filter.mp hq
      have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hp hq'.2.1).mp hpq
      exact hpk (hpq' ▸ hq'.2.2)
  · have hz' := riemannZeta_neg_nat_eq_bernoulli (2 * j - 1)
    have h1 : 1 ≤ 2 * j := by omega
    have e1 : (1 - ((2 * j : ℕ) : ℂ)) = -((2 * j - 1 : ℕ) : ℂ) := by
      push_cast [Nat.cast_sub h1]
      ring
    have e2 : 2 * j - 1 + 1 = 2 * j := by omega
    have e3 : (-1 : ℂ) ^ (2 * j - 1) = -1 := Odd.neg_one_pow ⟨j - 1, by omega⟩
    rw [e1, hz', e2, e3]
    push_cast [Nat.cast_sub h1]
    ring
