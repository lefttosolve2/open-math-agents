import OMAStatements.S_oeis_a299272

/-! Credit: @unserus

(1 - X)^3 (1 + X + X^2)^3 = (1 - X^3)^3 is invertible, so mk a times it is the numerator;
comparing coefficient n > 9, where the degree-9 numerator vanishes, gives the recurrence. -/

namespace OMAA299272Helpers
open OMA.S_oeis_a299272 PowerSeries

noncomputable def F : PowerSeries ℚ :=
  ((X ^ 2 + 1) * (X ^ 4 + 3 * X ^ 3 + 5 * X ^ 2 + 3 * X + 1) * (X + 1) ^ 3 : PowerSeries ℚ) *
    ((1 - X ^ 3) ^ 3)⁻¹

theorem mk_a : mk a = F := by
  ext n
  simp [a, F]

theorem F_mul : F * (1 - X ^ 3) ^ 3 =
    ((X ^ 2 + 1) * (X ^ 4 + 3 * X ^ 3 + 5 * X ^ 2 + 3 * X + 1) * (X + 1) ^ 3 : PowerSeries ℚ) := by
  have h0 : constantCoeff ((1 - X ^ 3) ^ 3 : PowerSeries ℚ) ≠ 0 := by simp
  unfold F
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ h0, mul_one]

theorem coeff_N (n : ℕ) (hn : 9 < n) :
    coeff n ((X ^ 2 + 1) * (X ^ 4 + 3 * X ^ 3 + 5 * X ^ 2 + 3 * X + 1) * (X + 1) ^ 3 :
      PowerSeries ℚ) = 0 := by
  have e : ((X ^ 2 + 1) * (X ^ 4 + 3 * X ^ 3 + 5 * X ^ 2 + 3 * X + 1) * (X + 1) ^ 3 :
      PowerSeries ℚ) =
      C 1 * X ^ 0 + C 6 * X ^ 1 + C 18 * X ^ 2 + C 34 * X ^ 3 + C 45 * X ^ 4 + C 45 * X ^ 5 +
        C 34 * X ^ 6 + C 18 * X ^ 7 + C 6 * X ^ 8 + C 1 * X ^ 9 := by
    simp only [map_ofNat, map_one]; ring
  rw [e]
  simp only [map_add, coeff_C_mul_X_pow]
  simp [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega,
    show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega,
    show n ≠ 8 by omega, show n ≠ 9 by omega]

theorem coeff_F_mul (n : ℕ) (hn : 9 ≤ n) :
    coeff n (F * (1 - X ^ 3) ^ 3) = a n - 3 * a (n - 3) + 3 * a (n - 6) - a (n - 9) := by
  have e : (F * (1 - X ^ 3) ^ 3 : PowerSeries ℚ) =
      F - C 3 * (F * X ^ 3) + C 3 * (F * X ^ 6) - F * X ^ 9 := by
    simp only [map_ofNat]; ring
  rw [e]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow']
  rw [if_pos (show 3 ≤ n by omega), if_pos (show 6 ≤ n by omega), if_pos hn]
  have ha : ∀ k, coeff k F = a k := fun k => by rw [← mk_a, coeff_mk]
  rw [ha, ha, ha, ha]

end OMAA299272Helpers

open OMAA299272Helpers OMA.S_oeis_a299272 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a299272.main := by
  refine ⟨?_, ?_⟩
  · rw [mk_a, show ((1 - X) ^ 3 * (1 + X + X ^ 2) ^ 3 : PowerSeries ℚ) = (1 - X ^ 3) ^ 3 by ring,
      F_mul]
    ring
  · intro n hn
    have h := coeff_F_mul n (by omega)
    rw [F_mul, coeff_N n hn] at h
    linarith
