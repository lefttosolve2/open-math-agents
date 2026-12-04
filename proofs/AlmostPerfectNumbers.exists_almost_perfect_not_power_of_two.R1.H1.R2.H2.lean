import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R2

-- Step AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R2.H2: hypothesis H2 of reduction AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R2
-- Credit: @zepedroc
-- H2 := ∀ a m : ℕ, 1 ≤ a → Odd m → 1 < m → 1 + (2 ^ (a + 1) - 1) * σ 1 m = 2 * (2 ^ a * m) → ∃ s : ℕ, m = s ^ 2 ∧ Odd s ∧ 1 < s ∧ ¬ s.Prime

/-!
# The odd part of an even almost perfect number is the square of an odd composite

Write `N = 2 ^ (a + 1)`; the hypothesis reads `1 + (N - 1) * σ(m) = N * m`.

* The right-hand side is even, so `(N - 1) * σ(m)` is odd and `σ(m)` is odd.
* For an odd `m` that is not a square, `σ(m)` is even: every divisor of `m` is odd, and
  `d ↦ m / d` is an involution of the divisors without fixed points, so the divisors
  cancel in pairs modulo `2`. Hence `m = s ^ 2`, with `s` odd and `s > 1`.
* If `s` were prime, then `σ(m) = 1 + s + s ^ 2` and the reformulation
  `(N - 1) * (σ(m) - m) = m - 1` would give `(N - 1) * (s + 1) = (s - 1) * (s + 1)`,
  that is `N = s`: impossible, `N` is even and `s` is odd.
-/

open scoped ArithmeticFunction.sigma

/-- For an odd `m` that is not a perfect square, `σ 1 m` is even: every divisor is odd,
and `d ↦ m / d` is a fixed-point-free involution of the divisors. -/
private lemma even_sigma_of_odd_of_not_isSquare {m : ℕ} (hm : Odd m) (hsq : ¬ IsSquare m) :
    Even (σ 1 m) := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hsq ⟨0, rfl⟩
  rw [← ZMod.natCast_eq_zero_iff_even, ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
  refine Finset.sum_involution (fun d _ => m / d) ?_ ?_ ?_ ?_
  · intro d hd
    have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
    have h1 : ((d : ℕ) : ZMod 2) = 1 :=
      ZMod.natCast_eq_one_iff_odd.mpr (hm.of_dvd_nat hdm)
    have h2 : ((m / d : ℕ) : ZMod 2) = 1 :=
      ZMod.natCast_eq_one_iff_odd.mpr (hm.of_dvd_nat (Nat.div_dvd_of_dvd hdm))
    rw [h1, h2]
    decide
  · intro d hd _ hfix
    have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
    apply hsq
    have h := Nat.div_mul_cancel hdm
    rw [hfix] at h
    exact ⟨d, h.symm⟩
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hm0⟩
  · intro d hd
    exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hm0

theorem OMA.solution : OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R2.H2 := by
  intro a m ha hm hm1 heq
  have hm0 : 0 < m := by omega
  have hkey : (2 ^ (a + 1) - 1) * (σ 1 m - m) = m - 1 :=
    OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R2.key_reformulation_aux
      hm0 heq
  -- `σ 1 m` is odd, since `1 + (N - 1) * σ 1 m` is even
  have hsigodd : Odd (σ 1 m) := by
    by_contra h
    rw [Nat.not_odd_iff_even] at h
    have h2 : Odd (1 + (2 ^ (a + 1) - 1) * σ 1 m) := (h.mul_left _).one_add
    rw [heq] at h2
    exact (Nat.not_odd_iff_even.mpr (even_two_mul _)) h2
  -- hence `m` is a perfect square
  have hsq : IsSquare m := by
    by_contra h
    exact (Nat.not_odd_iff_even.mpr (even_sigma_of_odd_of_not_isSquare hm h)) hsigodd
  obtain ⟨s, hs⟩ := hsq
  have hms : m = s ^ 2 := by rw [hs]; ring
  have hsodd : Odd s := by
    rw [hs] at hm
    exact (Nat.odd_mul.mp hm).1
  have hs1 : 1 < s := by
    by_contra h
    have h01 : s = 0 ∨ s = 1 := by omega
    rcases h01 with rfl | rfl <;> omega
  refine ⟨s, hms, hsodd, hs1, ?_⟩
  -- if `s` were prime then `σ 1 m = 1 + s + s ^ 2`, forcing `2 ^ (a + 1) = s`, which is even
  intro hp
  have hsig : σ 1 m = 1 + s + s ^ 2 := by
    rw [hms, ArithmeticFunction.sigma_one_apply_prime_pow hp]
    simp [Finset.sum_range_succ]
  rw [hsig, hms] at hkey
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
  have e1 : 1 + (t + 2) + (t + 2) ^ 2 - (t + 2) ^ 2 = t + 3 := by omega
  have e2 : (t + 2) ^ 2 - 1 = (t + 1) * (t + 3) := by
    have h : (t + 2) ^ 2 = (t + 1) * (t + 3) + 1 := by ring
    omega
  rw [e1, e2] at hkey
  have h3 : 2 ^ (a + 1) - 1 = t + 1 := Nat.eq_of_mul_eq_mul_right (by omega) hkey
  have hpos : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
  have h4 : t + 2 = 2 ^ (a + 1) := by omega
  have heven : Even (t + 2) := by
    rw [h4]
    exact Nat.even_pow.mpr ⟨even_two, by omega⟩
  exact (Nat.not_even_iff_odd.mpr hsodd) heven
