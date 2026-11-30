import OMAStatements.S_oeis_a182097

-- Problem: A182097: Expansion of 1/(1-x^2-x^3).
-- Upstream: formal-conjectures statements/oeis-a182097.lean:0 (declaration OMA.S_oeis_a182097.main)
-- Credit: @ssepic (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Compare coefficients: the coefficient of `x^n` in `D(x)(1 - x^2 - x^3)` is
`d n - [n ≥ 2] d (n-2) - [n ≥ 3] d (n-3)`, which is `1, 0, 0` for `n = 0, 1, 2` and
`d (n+3) - d (n+1) - d n = 0` for `n + 3`, by the recurrence.
-/

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a182097.main := by
  have h : PowerSeries.mk OMA.S_oeis_a182097.d * (1 - (X : PowerSeries ℤ) ^ 2 - X ^ 3) =
      PowerSeries.mk OMA.S_oeis_a182097.d - PowerSeries.mk OMA.S_oeis_a182097.d * X ^ 2 -
        PowerSeries.mk OMA.S_oeis_a182097.d * X ^ 3 := by ring
  rw [h]
  ext n
  simp only [map_sub, coeff_mul_X_pow', coeff_mk, coeff_one]
  match n with
  | 0 => simp [OMA.S_oeis_a182097.d]
  | 1 => simp [OMA.S_oeis_a182097.d]
  | 2 => simp [OMA.S_oeis_a182097.d]
  | n + 3 =>
    simp only [OMA.S_oeis_a182097.d, show 2 ≤ n + 3 by omega, show 3 ≤ n + 3 by omega, if_true,
      show n + 3 - 2 = n + 1 by omega, show n + 3 - 3 = n by omega,
      show (n + 3 = 0) = False by simp, if_false]
    ring
