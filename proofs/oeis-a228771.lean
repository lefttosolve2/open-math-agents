import OMAStatements.S_oeis_a228771
import Mathlib

/-!
Proof of R. J. Mathar's conjectured D-finite recurrence for OEIS A228771.

The square root series S satisfies S^2 = 1 - 4*X, and the generating function G satisfies
D * G = A + B * S with polynomials D = 2 - 10*X + 8*X^2,
A = -1 + 9*X - 27*X^2 + 35*X^3 - 28*X^4 + 8*X^5, and
B = 1 - 7*X + 15*X^2 - 13*X^3 + 6*X^4.
Differentiating both identities and eliminating S and S' yields a first-order inhomogeneous
linear ODE for G. Taking a polynomial combination of this ODE and its derivative, and
cancelling the factor B (which has constant term 1), yields a second-order ODE whose
coefficient at X^(n + 2) for n >= 7 is the stated recurrence.
-/

open OMA.S_oeis_a228771 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a228771.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) := (map_ofNat C c).symm
  have hb : PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) ^ 2 = 1 + X := by
    rw [sq, ← PowerSeries.binomialSeries_add,
      show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one]
  have hS : S ^ 2 = 1 - 4 * X := by
    rw [S, ← coe_substAlgHom (HasSubst.of_constantCoeff_zero' (by simp [R])),
      ← map_pow, hb, map_add, map_one, substAlgHom_X, R]
    ring
  simp only [a]
  generalize hd : ((-1 + 9 * X - 27 * X ^ 2 + 35 * X ^ 3 - 28 * X ^ 4 + 8 * X ^ 5 +
      (1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 6 * X ^ 4) * S) *
      (2 - 10 * X + 8 * X ^ 2 : ℚ⟦X⟧)⁻¹) = G
  have hG : (2 - 10 * X + 8 * X ^ 2) * G =
      -1 + 9 * X - 27 * X ^ 2 + 35 * X ^ 3 - 28 * X ^ 4 + 8 * X ^ 5 +
      (1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 6 * X ^ 4) * S := by
    rw [← hd, mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [e]), mul_one]
  have hS1 := congrArg (derivative ℚ) hS
  have hG1 := congrArg (derivative ℚ) hG
  simp [e, Derivation.leibniz] at hS1 hG1
  simp only [map_ofNat] at hS1 hG1
  have hT : (1 - 16 * X + 102 * X ^ 2 - 332 * X ^ 3 + 595 * X ^ 4 - 606 * X ^ 5 +
        352 * X ^ 6 - 96 * X ^ 7) * derivative ℚ G +
      (4 - 54 * X + 282 * X ^ 2 - 730 * X ^ 3 + 1020 * X ^ 4 - 780 * X ^ 5 + 240 * X ^ 6) * G =
      3 * X ^ 2 - 40 * X ^ 3 + 207 * X ^ 4 - 516 * X ^ 5 + 644 * X ^ 6 - 438 * X ^ 7 +
        168 * X ^ 8 - 48 * X ^ 9 := by
    refine mul_left_cancel₀ (a := (4 : ℚ⟦X⟧)) (fun z => by simpa [e] using congrArg constantCoeff z) ?_
    linear_combination
      2 * (1 - 4 * X) * (1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 6 * X ^ 4) * hG1
      - (2 * (1 - 4 * X) * (-7 + 30 * X - 39 * X ^ 2 + 24 * X ^ 3) +
          (1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 6 * X ^ 4) * (-4)) * hG
      + (1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 6 * X ^ 4) ^ 2 * S * hS1
      - 2 * (1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 6 * X ^ 4) ^ 2 * derivative ℚ S * hS
  have hT1 := congrArg (derivative ℚ) hT
  simp [e, Derivation.leibniz] at hT1
  simp only [map_ofNat] at hT1
  set T1 : ℚ⟦X⟧ := X * derivative ℚ G
  set T2 : ℚ⟦X⟧ := X * derivative ℚ T1
  have hT2 : T2 = X * derivative ℚ G + X ^ 2 * derivative ℚ (derivative ℚ G) := by
    simp only [T2, T1, Derivation.leibniz, derivative_X]
    ring
  have key :
      (-652) * T2 + (-652) * (X * T2) + 72365 * (X ^ 2 * T2) + (-410045) * (X ^ 3 * T2) +
        808312 * (X ^ 4 * T2) + (-469328) * (X ^ 5 * T2) +
      68623 * T1 + (-724121) * (X * T1) + 2561380 * (X ^ 2 * T1) + (-3229054) * (X ^ 3 * T1) +
        639098 * (X ^ 4 * T1) + 285176 * (X ^ 5 * T1) +
      271884 * (X * G) + (-2215470) * (X ^ 2 * G) + 5610000 * (X ^ 3 * G) +
        (-4991220) * (X ^ 4 * G) + 2220360 * (X ^ 5 * G) =
      200001 * X ^ 3 - 1642287 * X ^ 4 + 4465368 * X ^ 5 - 4015548 * X ^ 6 +
        2145732 * X ^ 7 - 1148064 * X ^ 8 := by
    refine mul_left_cancel₀ (a := 1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 6 * X ^ 4)
      (fun z => by simpa using congrArg constantCoeff z) ?_
    rw [hT2]
    linear_combination
      (-652 * X ^ 2 - 6520 * X ^ 3 + 29333 * X ^ 4) * hT1 +
      (67971 * X - 120858 * X ^ 2 - 120489 * X ^ 3) * hT
  have t (f : ℚ⟦X⟧) (i : ℕ) : coeff i (X * derivative ℚ f) = i * coeff i f := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h := congrArg (coeff (m + 9)) key
  simp [T2, T1, e, coeff_C_mul, t, coeff_X_pow_mul', coeff_derivative, Nat.add_assoc] at h ⊢
  linear_combination h
