import OMAStatements.S_oeis_a191531
import Mathlib

/-!
Proof of the conjectured D-finite recurrence for OEIS A191531.

The square root series S satisfies S ^ 2 = R = 1 - 4 * X ^ 2, and the generating series G satisfies
(1 - 4 * X + 5 * X ^ 2 - 2 * X ^ 3) * G = -1 + 2 * X + (1 - X) * S. Differentiating both
identities, eliminating S and S', and cancelling the factor 2 - 4 * X yields a first-order linear
differential equation T for G with polynomial coefficients. Combining T and its derivative T1 and
cancelling 1 - X yields a second-order linear differential equation whose X ^ (m + 4) coefficient
is the stated recurrence for n = m + 4.
-/

open OMA.S_oeis_a191531 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a191531.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) := (map_ofNat C c).symm
  have hb : PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) ^ 2 = 1 + X := by
    rw [sq, ← PowerSeries.binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
      PowerSeries.binomialSeries_nat, pow_one]
  have hS : S ^ 2 = 1 - 4 * X ^ 2 := by
    rw [S, ← coe_substAlgHom (HasSubst.of_constantCoeff_zero' (by simp [R])), ← map_pow, hb,
      map_add, map_one, substAlgHom_X, R]
    ring
  simp only [a]
  generalize hd :
    ((-1 + 2 * X + (1 - X) * S) * (1 - 4 * X + 5 * X ^ 2 - 2 * X ^ 3 : ℚ⟦X⟧)⁻¹) = G
  have hG : (1 - 4 * X + 5 * X ^ 2 - 2 * X ^ 3) * G = -1 + 2 * X + (1 - X) * S := by
    rw [← hd, mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [e]), mul_one]
  have t (i : ℕ) : coeff i (X * derivative ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have t2 (i : ℕ) : coeff i (X ^ 2 * derivative ℚ (derivative ℚ G)) = i * (i - 1) * coeff i G := by
    rcases i with _ | _ | i <;> simp [coeff_X_pow_mul', coeff_derivative]
    ring
  have h1 := congrArg (derivative ℚ) hS
  have h2 := congrArg (derivative ℚ) hG
  simp [e, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have T :
      (1 - 3 * X - X ^ 2 + 11 * X ^ 3 - 12 * X ^ 4 + 4 * X ^ 5) * derivative ℚ G
        + (-3 + 8 * X - 3 * X ^ 2 - 6 * X ^ 3 + 4 * X ^ 4) * G
        = 1 - 2 * X + 4 * X ^ 2 := by
    refine mul_left_cancel₀ (a := 2 - 4 * X)
      (fun z => by simpa [e] using congrArg constantCoeff z) ?_
    linear_combination (2 - 2 * X - 8 * X ^ 2 + 8 * X ^ 3) * h2
      - (-2 - 8 * X + 16 * X ^ 2) * hG
      + (1 - 2 * X + X ^ 2) * S * h1
      - (2 - 4 * X + 2 * X ^ 2) * derivative ℚ S * hS
  have T1 := congrArg (derivative ℚ) T
  simp [e, Derivation.leibniz] at T1
  simp only [map_ofNat] at T1
  have key :
      (X ^ 2 * derivative ℚ (derivative ℚ G))
        - 2 * (X * (X ^ 2 * derivative ℚ (derivative ℚ G)))
        - 3 * (X ^ 2 * (X ^ 2 * derivative ℚ (derivative ℚ G)))
        + 8 * (X ^ 3 * (X ^ 2 * derivative ℚ (derivative ℚ G)))
        - 4 * (X ^ 4 * (X ^ 2 * derivative ℚ (derivative ℚ G)))
        - 2 * (X * derivative ℚ G)
        - 2 * (X * (X * derivative ℚ G))
        + 6 * (X ^ 2 * (X * derivative ℚ G))
        + 14 * (X ^ 3 * (X * derivative ℚ G))
        - 16 * (X ^ 4 * (X * derivative ℚ G))
        + 6 * (X * G)
        - 2 * (X ^ 2 * G)
        - 2 * (X ^ 3 * G)
        - 8 * (X ^ 4 * G)
        = -2 * X := by
    refine mul_left_cancel₀ (a := 1 - X) (fun z => by simpa using congrArg constantCoeff z) ?_
    linear_combination (-2 * X) * T + X ^ 2 * T1
  have h := congrArg (coeff (m + 4)) key
  simp [e, coeff_C_mul, t, t2, coeff_X_pow_mul'] at h ⊢
  linear_combination h
