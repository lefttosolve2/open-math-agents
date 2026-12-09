import OMAReductions.R_oeis_a376084_R1

-- Step oeis-a376084.R1.H2: hypothesis H2 of reduction oeis-a376084.R1
-- Credit: @poyih (proof written by Claude Code, Anthropic)
-- H2 := Tendsto (fun n : ℕ => ((A006879 n - a n : ℕ) : ℝ) / (10 : ℝ) ^ n)     atTop (nhds 0)
--
-- Paper proof. The `n`-digit primes are primes `≤ 10 ^ n`, so `A006879 n ≤ π (10 ^ n)`.
-- Chebyshev's upper bound (`Chebyshev.eventually_primeCounting_le` with `ε = 1`) gives, for all
-- large real `x`, `π ⌊x⌋₊ ≤ (log 4 + 1) x / log x`; at `x = 10 ^ n` (which tends to infinity)
-- this reads `π (10 ^ n) ≤ (log 4 + 1) 10 ^ n / (n log 10)`. Hence eventually
-- `0 ≤ A006879 n / 10 ^ n ≤ ((log 4 + 1) / log 10) / n → 0`: the primes have density zero among
-- the `n`-digit integers. Since `0 ≤ A006879 n - a n ≤ A006879 n` (truncated subtraction),
-- the quotient in H2 is squeezed to `0` as well. Nothing about digit patterns is needed.

/-- The `n`-digit primes are among the primes `≤ 10 ^ n`. -/
private lemma A006879_le_primeCounting (n : ℕ) :
    OMA.S_oeis_a376084.A006879 n ≤ Nat.primeCounting (10 ^ n) := by
  rw [OMA.S_oeis_a376084.A006879, ← Nat.primesLE_card_eq_primeCounting, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard
    (fun p hp => Finset.mem_coe.mpr (Nat.mem_primesLE.mpr ⟨hp.2.2.le, hp.1⟩))
    (Finset.finite_toSet _)

/-- Chebyshev at `x = 10 ^ n`: eventually `A006879 n ≤ ((log 4 + 1) / log 10) / n * 10 ^ n`. -/
private lemma A006879_le_eventually :
    ∀ᶠ n : ℕ in Filter.atTop, (OMA.S_oeis_a376084.A006879 n : ℝ) / (10 : ℝ) ^ n ≤
      (Real.log 4 + 1) / Real.log 10 / (n : ℝ) := by
  have hev := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 10)).eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hev] with n hn
  have hn' : (Nat.primeCounting ⌊(10 : ℝ) ^ n⌋₊ : ℝ) ≤
      (Real.log 4 + 1) * (10 : ℝ) ^ n / Real.log ((10 : ℝ) ^ n) := hn
  have hfl : ⌊(10 : ℝ) ^ n⌋₊ = 10 ^ n := by
    rw [show (10 : ℝ) ^ n = ((10 ^ n : ℕ) : ℝ) by norm_cast, Nat.floor_natCast]
  rw [hfl, Real.log_pow] at hn'
  have hA : (OMA.S_oeis_a376084.A006879 n : ℝ) ≤ (Nat.primeCounting (10 ^ n) : ℝ) := by
    exact_mod_cast A006879_le_primeCounting n
  have h10 : (0 : ℝ) < (10 : ℝ) ^ n := by positivity
  show (OMA.S_oeis_a376084.A006879 n : ℝ) / (10 : ℝ) ^ n ≤
    (Real.log 4 + 1) / Real.log 10 / (n : ℝ)
  rw [div_le_iff₀ h10]
  calc (OMA.S_oeis_a376084.A006879 n : ℝ) ≤ (Nat.primeCounting (10 ^ n) : ℝ) := hA
    _ ≤ (Real.log 4 + 1) * (10 : ℝ) ^ n / ((n : ℝ) * Real.log 10) := hn'
    _ = (Real.log 4 + 1) / Real.log 10 / (n : ℝ) * (10 : ℝ) ^ n := by ring

/-- The primes have density zero among the `n`-digit integers. -/
private lemma A006879_div_tendsto_zero :
    Filter.Tendsto (fun n : ℕ => (OMA.S_oeis_a376084.A006879 n : ℝ) / (10 : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
  have hnonneg : ∀ n : ℕ, (0 : ℝ) ≤ (OMA.S_oeis_a376084.A006879 n : ℝ) / (10 : ℝ) ^ n :=
    fun n => div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) n)
  exact squeeze_zero' (Filter.Eventually.of_forall hnonneg) A006879_le_eventually
    (tendsto_const_div_atTop_nhds_zero_nat ((Real.log 4 + 1) / Real.log 10))

theorem OMA.solution : OMA.R_oeis_a376084_R1.H2 := by
  unfold OMA.R_oeis_a376084_R1.H2
  have hnonneg : ∀ n : ℕ, (0 : ℝ) ≤
      ((OMA.S_oeis_a376084.A006879 n - OMA.S_oeis_a376084.a n : ℕ) : ℝ) / (10 : ℝ) ^ n :=
    fun n => div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) n)
  have hle : ∀ n : ℕ,
      ((OMA.S_oeis_a376084.A006879 n - OMA.S_oeis_a376084.a n : ℕ) : ℝ) / (10 : ℝ) ^ n ≤
        (OMA.S_oeis_a376084.A006879 n : ℝ) / (10 : ℝ) ^ n :=
    fun n => div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _))
      (pow_nonneg (by norm_num) n)
  exact squeeze_zero' (Filter.Eventually.of_forall hnonneg) (Filter.Eventually.of_forall hle)
    A006879_div_tendsto_zero
