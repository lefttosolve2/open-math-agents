import OMAStatements.S_mo_310754
import Mathlib

-- Proof of mo-310754: once X (m + 1) = 2, the recurrence yields X (n + m + 1) = 2 * (sqrt alpha)^n,
-- which converges to 0 since 0 < sqrt alpha < 1.
-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_310754.main := by
  intro α X hα0 hα1 hX0 _hX1 hrec hk
  obtain ⟨k, hk⟩ := hk
  cases k with
  | zero =>
    rw [hX0] at hk
    linarith
  | succ m =>
    have hsqα : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα0.le
    have hstep1 : X (1 + (m + 1)) = 2 * Real.sqrt α ^ 1 := by
      have h1 := hrec m
      have hidx : 1 + (m + 1) = m + 2 := by omega
      rw [hidx, h1, hk]
      have hrad :
          α * 2 ^ 2 + (2 ^ 2 - α * X m ^ 2) * (2 - 2) ^ 2 / 2 ^ 2 =
            (2 * Real.sqrt α) ^ 2 := by
        rw [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, add_zero]
        calc α * 2 ^ 2 = 4 * Real.sqrt α ^ 2 := by rw [hsqα]; ring
          _ = (2 * Real.sqrt α) ^ 2 := by ring
      rw [hrad, Real.sqrt_sq (mul_nonneg (by norm_num) (Real.sqrt_nonneg α)), pow_one]
    have htail :
        ∀ n : ℕ,
          X (n + (m + 1)) = 2 * Real.sqrt α ^ n ∧
          X (n + 1 + (m + 1)) = 2 * Real.sqrt α ^ (n + 1) := by
      intro n
      induction n with
      | zero =>
        refine ⟨?_, hstep1⟩
        rw [zero_add, pow_zero, mul_one]
        exact hk
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        have hidx0 : n + 1 + (m + 1) = (n + (m + 1)) + 1 := by omega
        have hidx1 : n + 1 + 1 + (m + 1) = (n + (m + 1)) + 2 := by omega
        rw [hidx1, hrec (n + (m + 1)), ← hidx0, ih.1, ih.2]
        have hzero :
            (2 * Real.sqrt α ^ (n + 1)) ^ 2 - α * (2 * Real.sqrt α ^ n) ^ 2 = 0 := by
          calc (2 * Real.sqrt α ^ (n + 1)) ^ 2 - α * (2 * Real.sqrt α ^ n) ^ 2
              = 4 * (Real.sqrt α ^ n) ^ 2 * (Real.sqrt α ^ 2 - α) := by ring
            _ = 4 * (Real.sqrt α ^ n) ^ 2 * (α - α) := by rw [hsqα]
            _ = 0 := by ring
        have hrad :
            α * (2 * Real.sqrt α ^ (n + 1)) ^ 2 +
              ((2 * Real.sqrt α ^ (n + 1)) ^ 2 - α * (2 * Real.sqrt α ^ n) ^ 2) *
                (2 - 2 * Real.sqrt α ^ (n + 1)) ^ 2 / (2 * Real.sqrt α ^ (n + 1)) ^ 2 =
            (2 * Real.sqrt α ^ (n + 2)) ^ 2 := by
          rw [hzero, zero_mul, zero_div, add_zero]
          calc α * (2 * Real.sqrt α ^ (n + 1)) ^ 2
              = Real.sqrt α ^ 2 * (2 * Real.sqrt α ^ (n + 1)) ^ 2 := by rw [hsqα]
            _ = (2 * Real.sqrt α ^ (n + 2)) ^ 2 := by ring
        rw [hrad, Real.sqrt_sq (mul_nonneg (by norm_num) (pow_nonneg (Real.sqrt_nonneg α) _))]
    have hsqrt_lt : Real.sqrt α < 1 := by
      by_contra hge
      have h1 : 1 ≤ Real.sqrt α := le_of_not_gt hge
      have h2 : 1 ≤ Real.sqrt α ^ 2 := by nlinarith
      rw [hsqα] at h2
      linarith
    have hpow : Filter.Tendsto (fun n : ℕ => Real.sqrt α ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg α) hsqrt_lt
    have hlim : Filter.Tendsto (fun n : ℕ => 2 * Real.sqrt α ^ n) Filter.atTop (nhds 0) :=
      mul_zero (2 : ℝ) ▸ Filter.Tendsto.const_mul (2 : ℝ) hpow
    have hfun : (fun n : ℕ => X (n + (m + 1))) = (fun n : ℕ => 2 * Real.sqrt α ^ n) :=
      funext fun n => (htail n).1
    refine (Filter.tendsto_add_atTop_iff_nat (m + 1)).mp ?_
    rw [hfun]
    exact hlim
