import OMAStatements.S_oeis_a299272

-- Problem: A299272, Barker's g.f. and recurrence, from the g.f. recorded in the entry.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! (1 - x)^3 (1 + x + x^2)^3 = (1 - x^3)^3, and the series of a times (1 - x^3)^3 is the
numerator. The recurrence is the coefficient of x^n, n ≥ 10, of the g.f. identity (the numerator
has degree 9). -/

namespace OMA_A299272_Proof

open OMA.S_oeis_a299272 PowerSeries

theorem hD1 : constantCoeff ((1 - X ^ 3) ^ 3 : PowerSeries ℚ) ≠ 0 := by
  simp

theorem mkb : mk a * (1 - X ^ 3) ^ 3 =
    ((X ^ 2 + 1) * (X ^ 4 + 3 * X ^ 3 + 5 * X ^ 2 + 3 * X + 1) * (X + 1) ^ 3 : PowerSeries ℚ) := by
  have e : mk a =
      ((X ^ 2 + 1) * (X ^ 4 + 3 * X ^ 3 + 5 * X ^ 2 + 3 * X + 1) * (X + 1) ^ 3 : PowerSeries ℚ) *
        ((1 - X ^ 3) ^ 3)⁻¹ := by
    ext n
    rw [coeff_mk]
    rfl
  rw [e, mul_assoc, PowerSeries.inv_mul_cancel _ hD1, mul_one]

theorem gf : mk a * ((1 - X) ^ 3 * (1 + X + X ^ 2) ^ 3) =
    ((1 + X) ^ 3 * (1 + X ^ 2) * (1 + 3 * X + 5 * X ^ 2 + 3 * X ^ 3 + X ^ 4) : PowerSeries ℚ) := by
  have e : ((1 - X) ^ 3 * (1 + X + X ^ 2) ^ 3 : PowerSeries ℚ) = (1 - X ^ 3) ^ 3 := by
    ring
  rw [e, mkb]
  ring

theorem recur (n : ℕ) (hn : 9 < n) : a n = 3 * a (n - 3) - 3 * a (n - 6) + a (n - 9) := by
  have el : ∀ S : PowerSeries ℚ, S * ((1 - X) ^ 3 * (1 + X + X ^ 2) ^ 3) =
      C (1 : ℚ) * (S * X ^ 0) + C (-3 : ℚ) * (S * X ^ 3) + C (3 : ℚ) * (S * X ^ 6) +
        C (-1 : ℚ) * (S * X ^ 9) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : ((1 + X) ^ 3 * (1 + X ^ 2) * (1 + 3 * X + 5 * X ^ 2 + 3 * X ^ 3 + X ^ 4) :
      PowerSeries ℚ) =
      (X ^ 0 : PowerSeries ℚ) * C (1 : ℚ) + (X ^ 1 : PowerSeries ℚ) * C (6 : ℚ) +
        (X ^ 2 : PowerSeries ℚ) * C (18 : ℚ) + (X ^ 3 : PowerSeries ℚ) * C (34 : ℚ) +
        (X ^ 4 : PowerSeries ℚ) * C (45 : ℚ) + (X ^ 5 : PowerSeries ℚ) * C (45 : ℚ) +
        (X ^ 6 : PowerSeries ℚ) * C (34 : ℚ) + (X ^ 7 : PowerSeries ℚ) * C (18 : ℚ) +
        (X ^ 8 : PowerSeries ℚ) * C (6 : ℚ) + (X ^ 9 : PowerSeries ℚ) * C (1 : ℚ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  have h := gf
  rw [el, er] at h
  have hc := congrArg (coeff n) h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C,
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk] at hc
  simp at hc
  rw [show m + 10 - 3 = m + 7 by omega, show m + 10 - 6 = m + 4 by omega,
    show m + 10 - 9 = m + 1 by omega]
  linarith

end OMA_A299272_Proof

open OMA.S_oeis_a299272 OMA_A299272_Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a299272.main := ⟨gf, recur⟩
