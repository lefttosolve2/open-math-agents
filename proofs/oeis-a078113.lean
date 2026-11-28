import OMAStatements.S_oeis_a078113
import Mathlib


open PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a078113.main) := by
  rintro ⟨-, -, h⟩
  have h1 := congrArg (PowerSeries.coeff 1) h
  have hP : ((X : ℚ⟦X⟧) - 1) * (2 * X ^ 2 - 1) = 1 - X - 2 * X ^ 2 + 2 * X ^ 3 := by ring
  rw [hP, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ] at h1
  simp [coeff_X_pow, map_sub, map_add, map_mul, map_ofNat] at h1
  have : (0 : ℚ) ≤ (OMA.S_oeis_a078113.a 1 : ℚ) := Nat.cast_nonneg _
  linarith
