import OMAStatements.S_oeis_a381362

/-!
# OEIS A381362

We prove that if `A : PowerSeries ℤ` has constant term `1` and satisfies the
coefficient-wise functional equation of OEIS A381362, then every positive-index
coefficient of `A` is congruent to `2` modulo `4`.

The proof proceeds in four short steps:
1. By induction on `r`, every coefficient of `A + 1` is even.
2. Consequently, every coefficient of any product `(1 + X) * (A + 1) * P` is even.
3. For every `r ≥ 1`, the functional equation expresses the `r`-th coefficient of
   `(1 + X) * (A + 1)` as twice a sum of even integers, so it is divisible by `4`.
4. By induction on `r ≥ 1`, the recurrence `coeff r A + coeff (r - 1) (A + 1) ≡ 0 (mod 4)`
   with `coeff 0 (A + 1) = 2` yields `coeff r A % 4 = 2`.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a381362.main := by
  intro A h0 heq
  have hmul_succ : ∀ (F : PowerSeries ℤ) (r : ℕ),
      PowerSeries.coeff (r + 1) ((1 + PowerSeries.X) * F) =
        PowerSeries.coeff (r + 1) F + PowerSeries.coeff r F := by
    intro F r
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul]
  have hc0 : PowerSeries.coeff 0 (A + 1) = 2 := by
    rw [map_add, PowerSeries.coeff_zero_eq_constantCoeff, h0]
    simp
  have hc_succ : ∀ r : ℕ, PowerSeries.coeff (r + 1) (A + 1) = PowerSeries.coeff (r + 1) A := by
    intro r
    rw [map_add, PowerSeries.coeff_one]
    simp
  have heven : ∀ r : ℕ, 2 ∣ PowerSeries.coeff r (A + 1) := by
    intro r
    induction r with
    | zero =>
      rw [hc0]
    | succ r ih =>
      have h := heq (r + 1)
      rw [hmul_succ] at h
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add] at h
      rcases ih with ⟨k, hk⟩
      refine ⟨(∑ n ∈ Finset.Icc 1 (r + 1),
        PowerSeries.coeff (r + 1)
          ((1 + PowerSeries.X) * (A + 1) *
            (PowerSeries.X ^ n * A ^ n * (A ^ n + PowerSeries.X) ^ (2 * n - 1) *
                (A + PowerSeries.X ^ n) ^ (2 * n - 1) +
              PowerSeries.X ^ (2 * n ^ 2) * A ^ (2 * n ^ 2) *
                (Ring.inverse (1 + PowerSeries.X * A ^ n)) ^ (2 * n + 1) *
                (Ring.inverse (1 + PowerSeries.X ^ n * A)) ^ (2 * n + 1)))) - k, ?_⟩
      omega
  have heven_mul : ∀ (P : PowerSeries ℤ) (r : ℕ),
      2 ∣ PowerSeries.coeff r ((1 + PowerSeries.X) * (A + 1) * P) := by
    intro P r
    have hreassoc : (1 + PowerSeries.X) * (A + 1) * P = (A + 1) * ((1 + PowerSeries.X) * P) := by
      ring
    rw [hreassoc, PowerSeries.coeff_mul]
    refine Finset.dvd_sum fun p _ => ?_
    exact dvd_mul_of_dvd_left (heven p.1) _
  have hdvd4 : ∀ r : ℕ, 1 ≤ r → 4 ∣ PowerSeries.coeff r ((1 + PowerSeries.X) * (A + 1)) := by
    intro r hr
    have h := heq r
    have hr0 : r ≠ 0 := by omega
    simp only [hr0, ↓reduceIte, zero_add] at h
    rw [h]
    have hsum : 2 ∣ ∑ n ∈ Finset.Icc 1 r,
        PowerSeries.coeff r
          ((1 + PowerSeries.X) * (A + 1) *
            (PowerSeries.X ^ n * A ^ n * (A ^ n + PowerSeries.X) ^ (2 * n - 1) *
                (A + PowerSeries.X ^ n) ^ (2 * n - 1) +
              PowerSeries.X ^ (2 * n ^ 2) * A ^ (2 * n ^ 2) *
                (Ring.inverse (1 + PowerSeries.X * A ^ n)) ^ (2 * n + 1) *
                (Ring.inverse (1 + PowerSeries.X ^ n * A)) ^ (2 * n + 1))) :=
      Finset.dvd_sum fun n _ => heven_mul _ r
    rcases hsum with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    have h4 := hdvd4 (r + 1) (by omega)
    rw [hmul_succ, hc_succ] at h4
    rcases h4 with ⟨k, hk⟩
    cases r with
    | zero =>
      rw [hc0] at hk
      omega
    | succ r =>
      rw [hc_succ] at hk
      have hr' : PowerSeries.coeff (r + 1) A % 4 = 2 := ih (by omega)
      omega
