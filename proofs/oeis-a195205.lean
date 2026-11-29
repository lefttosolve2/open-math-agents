import OMAStatements.S_oeis_a195205

open Polynomial

open OMA.S_oeis_a195205 in
/-- The statement as formalized is false. In `cf`, the scalar action `c m • PowerSeries.X` of
`c m : ℤ[X]` on `PowerSeries ℤ[X]` is resolved by `PowerSeries.algebraPolynomial`, which sends the
polynomial variable to the power-series variable. So `c 0 • X = 3 * X ^ 2`, every truncation
`cf (N + 1) 0` has zero coefficient of `z ^ 1`, while `P 1 = 3 * X ≠ 0`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a195205.main) := by
  intro h
  obtain ⟨N0, hN⟩ := h 1
  have h1 := hN (N0 + 1) (by omega)
  have hX : algebraMap ℤ[X] (PowerSeries ℤ[X]) X = PowerSeries.X := by
    simp [PowerSeries.algebraMap_apply']
  have hc0 : c 0 = X + X + X := by
    have h3 : c 0 = 3 * X := by simp [c]
    rw [h3]; ring
  have hc : (c 0 • (PowerSeries.X : PowerSeries ℤ[X])) = PowerSeries.X ^ 2 * 3 := by
    rw [Algebra.smul_def, hc0, map_add, map_add, hX]; ring
  have hφ : cf (N0 + 1) 0 =
      PowerSeries.invOfUnit (1 - (c 0 • PowerSeries.X) * cf N0 (0 + 1)) 1 := by rw [cf]
  rw [hφ, hc] at h1
  have hmul : (1 - PowerSeries.X ^ 2 * 3 * cf N0 (0 + 1)) *
      PowerSeries.invOfUnit (1 - PowerSeries.X ^ 2 * 3 * cf N0 (0 + 1)) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by simp)
  have hY : PowerSeries.invOfUnit (1 - PowerSeries.X ^ 2 * 3 * cf N0 (0 + 1)) 1 =
      1 + PowerSeries.X ^ 2 * (3 * cf N0 (0 + 1) *
        PowerSeries.invOfUnit (1 - PowerSeries.X ^ 2 * 3 * cf N0 (0 + 1)) 1) := by
    linear_combination hmul
  rw [hY, map_add, PowerSeries.coeff_X_pow_mul', if_neg (by omega), add_zero,
    PowerSeries.coeff_one, if_neg (by omega)] at h1
  have hP : (P 1).eval 1 = 3 := by
    simp [P]
  rw [← h1] at hP
  simp at hP
