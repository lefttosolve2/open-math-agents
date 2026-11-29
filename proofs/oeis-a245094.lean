import OMAStatements.S_oeis_a245094

-- Problem: A245094, Barker's conjectures (and Friedlich's form) for the program of the entry.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! From a(6) = 24 and the increments 3, 6 for odd, even n ≥ 7: a(2m) = 9m - 3 and a(2m+1) = 9m
for m ≥ 3 (induction). This gives the closed form, Friedlich's form and the recurrence for
n ≥ 9; the g.f. denominator is 1 - x - x^2 + x^3, so the coefficients of the product vanish
from x^9 on, and the first 9 are computed. -/

namespace OMA_A245094_Proof

open OMA.S_oeis_a245094 PowerSeries

theorem pair (j : ℕ) : a (2 * (j + 3)) = 9 * (j + 3) - 3 ∧ a (2 * (j + 3) + 1) = 9 * (j + 3) := by
  induction j with
  | zero => exact ⟨by decide, by decide⟩
  | succ j ih =>
    have e1 : a (2 * (j + 1 + 3)) = a (2 * (j + 3) + 1) + 6 := by
      rw [show 2 * (j + 1 + 3) = (2 * j + 1) + 7 by ring]
      show a ((2 * j + 1) + 6) + (if ((2 * j + 1) + 7) % 2 = 1 then 3 else 6) = _
      rw [if_neg (by omega), show (2 * j + 1) + 6 = 2 * (j + 3) + 1 by ring]
    have e2 : a (2 * (j + 1 + 3) + 1) = a (2 * (j + 1 + 3)) + 3 := by
      rw [show 2 * (j + 1 + 3) + 1 = (2 * j + 2) + 7 by ring]
      show a ((2 * j + 2) + 6) + (if ((2 * j + 2) + 7) % 2 = 1 then 3 else 6) = _
      rw [if_pos (by omega), show (2 * j + 2) + 6 = 2 * (j + 1 + 3) by ring]
    constructor
    · rw [e1, ih.2]; omega
    · rw [e2, e1, ih.2]; omega

theorem closedQ (n : ℕ) (hn : 5 < n) : (a n : ℚ) = 3 * ((-1) ^ n + 6 * n - 5) / 4 := by
  obtain ⟨m, hm | hm⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
  · subst hm
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 3 := ⟨m - 3, by omega⟩
    rw [(pair j).1, pow_mul]
    norm_num
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  · subst hm
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 3 := ⟨m - 3, by omega⟩
    rw [(pair j).2, pow_succ, pow_mul]
    norm_num
    ring

theorem rec9 (m : ℕ) : (a (m + 9) : ℤ) = a (m + 8) + a (m + 7) - a (m + 6) := by
  have h9 := closedQ (m + 9) (by omega)
  have h8 := closedQ (m + 8) (by omega)
  have h7 := closedQ (m + 7) (by omega)
  have h6 := closedQ (m + 6) (by omega)
  have e : ((a (m + 9) : ℤ) : ℚ) = ((a (m + 8) + a (m + 7) - a (m + 6) : ℤ) : ℚ) := by
    push_cast
    rw [h9, h8, h7, h6]
    rw [show m + 9 = (m + 6) + 3 by ring, show m + 8 = (m + 6) + 2 by ring,
      show m + 7 = (m + 6) + 1 by ring, pow_add, pow_add, pow_add]
    push_cast
    ring
  exact_mod_cast e

theorem v0 : a 0 = 1 := by decide
theorem v1 : a 1 = 2 := by decide
theorem v2 : a 2 = 4 := by decide
theorem v3 : a 3 = 8 := by decide
theorem v4 : a 4 = 13 := by decide
theorem v5 : a 5 = 20 := by decide
theorem v6 : a 6 = 24 := by decide
theorem v7 : a 7 = 27 := by decide
theorem v8 : a 8 = 33 := by decide

theorem recD (m : ℕ) : (1 : ℤ) * (a (m + 9) : ℤ) + (-1 : ℤ) * (a (m + 8) : ℤ) + (-1 : ℤ) * (a (m + 7) : ℤ) + (1 : ℤ) * (a (m + 6) : ℤ) = 0 := by
  have h := rec9 m
  linarith

theorem gf : PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) ^ 2 * (X + 1)) = (2 * X ^ 8 - 4 * X ^ 7 - X ^ 6 + 3 * X ^ 5 + 3 * X ^ 4 + 3 * X ^ 3 + X ^ 2 + X + 1 : PowerSeries ℤ) := by
  have el : ∀ S : PowerSeries ℤ, S * ((X - 1) ^ 2 * (X + 1)) = C (1 : ℤ) * (S * X ^ 0) + C (-1 : ℤ) * (S * X ^ 1) + C (-1 : ℤ) * (S * X ^ 2) + C (1 : ℤ) * (S * X ^ 3) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (2 * X ^ 8 - 4 * X ^ 7 - X ^ 6 + 3 * X ^ 5 + 3 * X ^ 4 + 3 * X ^ 3 + X ^ 2 + X + 1 : PowerSeries ℤ) = (X ^ 0 : PowerSeries ℤ) * C (1 : ℤ) + (X ^ 1 : PowerSeries ℤ) * C (1 : ℤ) + (X ^ 2 : PowerSeries ℤ) * C (1 : ℤ) + (X ^ 3 : PowerSeries ℤ) * C (3 : ℤ) + (X ^ 4 : PowerSeries ℤ) * C (3 : ℤ) + (X ^ 5 : PowerSeries ℤ) * C (3 : ℤ) + (X ^ 6 : PowerSeries ℤ) * C (-1 : ℤ) + (X ^ 7 : PowerSeries ℤ) * C (-4 : ℤ) + (X ^ 8 : PowerSeries ℤ) * C (2 : ℤ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er]
  ext n
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 9 with h | h
  · interval_cases n <;> simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    have hr := recD m
    simp
    linarith

end OMA_A245094_Proof

open OMA.S_oeis_a245094 OMA_A245094_Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a245094.main := by
  refine ⟨closedQ, fun n hn => ?_, gf, fun m hm => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    rw [show k + 9 - 1 = k + 8 by omega, show k + 9 - 2 = k + 7 by omega,
      show k + 9 - 3 = k + 6 by omega]
    exact rec9 k
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 3 := ⟨m - 3, by omega⟩
    obtain ⟨h1, h2⟩ := pair j
    exact ⟨by rw [h1]; omega, h2⟩
