import OMAStatements.S_oeis_a228771
import Mathlib

/-!
Differentiating the defining relations for the square root S and the generating series G
eliminates S and gives a first-order equation for G. Combining that equation with its
derivative gives the second-order equation whose coefficients yield the recurrence.
-/

open OMA.S_oeis_a228771 PowerSeries

namespace A228771

lemma lit (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) := (map_ofNat C c).symm

lemma S_sq : S ^ 2 = R := by
  have hb : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) ^ 2 = 1 + X := by
    rw [sq, ← PowerSeries.binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = ((1 : ℕ) : ℚ) by norm_num,
      PowerSeries.binomialSeries_nat, pow_one]
  have hs : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' (by simp [R])
  rw [S, ← coe_substAlgHom hs, ← map_pow, hb, map_add, map_one, substAlgHom_X]
  ring

lemma t1 (G : ℚ⟦X⟧) (i : ℕ) : coeff i (X * derivative ℚ G) = (i : ℚ) * coeff i G := by
  cases i with
  | zero => simp
  | succ i => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

lemma t2 (G : ℚ⟦X⟧) (i : ℕ) :
    coeff i (X ^ 2 * derivative ℚ (derivative ℚ G)) = (i : ℚ) * ((i : ℚ) - 1) * coeff i G := by
  rcases i with _ | _ | i
  · simp
  · simp [pow_two, mul_assoc, coeff_succ_X_mul]
  · rw [pow_two, mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul, coeff_derivative, coeff_derivative]
    push_cast; ring

set_option maxHeartbeats 2000000 in
lemma key (G : ℚ⟦X⟧)
    (hG : (2 - 10 * X + 8 * X ^ 2) * G =
      -1 + 9 * X - 27 * X ^ 2 + 35 * X ^ 3 - 28 * X ^ 4 + 8 * X ^ 5 +
      (1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 6 * X ^ 4) * S) :
    let U := X * derivative ℚ G
    let V := X ^ 2 * derivative ℚ (derivative ℚ G)
    2220360 * (X ^ 5 * G) - 4991220 * (X ^ 4 * G) + 5610000 * (X ^ 3 * G)
      - 2215470 * (X ^ 2 * G) + 271884 * (X * G)
      - 184152 * (X ^ 5 * U) + 1447410 * (X ^ 4 * U) - 3639099 * (X ^ 3 * U)
      + 2633745 * (X ^ 2 * U) - 724773 * (X * U) + 67971 * U
      - 469328 * (X ^ 5 * V) + 808312 * (X ^ 4 * V) - 410045 * (X ^ 3 * V)
      + 72365 * (X ^ 2 * V) - 652 * (X * V) - 652 * V =
      200001 * X ^ 3 - 1642287 * X ^ 4 + 4465368 * X ^ 5 - 4015548 * X ^ 6
      + 2145732 * X ^ 7 - 1148064 * X ^ 8 := by
  dsimp only
  have hS : S ^ 2 = (1 - 4 * X) := by rw [S_sq, R]
  -- Differentiate the square-root identity, then eliminate its derivative.
  have h1 : S * derivative ℚ S = -2 := by
    have h := congrArg (derivative ℚ) hS
    simp [lit, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
    simp only [map_ofNat] at h
    apply mul_left_cancel₀ (a := (2 : ℚ⟦X⟧)) (fun z => by simpa [lit] using congrArg constantCoeff z)
    linear_combination h
  have ds : (1 - 4 * X) * derivative ℚ S = -2 * S := by
    linear_combination S * h1 - derivative ℚ S * hS
  have dG := congrArg (derivative ℚ) hG
  simp [lit, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at dG
  simp only [map_ofNat] at dG
  -- Eliminate S to get a first-order equation for G.
  have ode :
      (2 - 32 * X + 204 * X ^ 2 - 664 * X ^ 3 + 1190 * X ^ 4 - 1212 * X ^ 5 + 704 * X ^ 6 - 192 * X ^ 7) * derivative ℚ G
      + (8 - 108 * X + 564 * X ^ 2 - 1460 * X ^ 3 + 2040 * X ^ 4 - 1560 * X ^ 5 + 480 * X ^ 6) * G
      = 6 * X ^ 2 - 80 * X ^ 3 + 414 * X ^ 4 - 1032 * X ^ 5 + 1288 * X ^ 6 - 876 * X ^ 7 + 336 * X ^ 8 - 96 * X ^ 9 := by
    let B : ℚ⟦X⟧ := 1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 6 * X ^ 4
    let B' : ℚ⟦X⟧ := -7 + 30 * X - 39 * X ^ 2 + 24 * X ^ 3
    linear_combination (norm := (dsimp [B, B']; ring)) ((1 - 4 * X) * B) * dG -
      ((1 - 4 * X) * B' - 2 * B) * hG + B ^ 2 * ds
  have dode := congrArg (derivative ℚ) ode
  simp [lit, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at dode
  simp only [map_ofNat] at dode
  apply mul_left_cancel₀ (a := 2 - 14 * X + 30 * X ^ 2 - 26 * X ^ 3 + 12 * X ^ 4)
    (fun z => by simpa [lit] using congrArg constantCoeff z)
  linear_combination (67971 * X - 120858 * X ^ 2 - 120489 * X ^ 3) * ode +
    (-652 * X ^ 2 - 6520 * X ^ 3 + 29333 * X ^ 4) * dode

end A228771

theorem OMA.solution : type_of% @OMA.S_oeis_a228771.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  let Q := (2 - 10 * X + 8 * X ^ 2 : ℚ⟦X⟧)
  let P : ℚ⟦X⟧ :=
    -1 + 9 * X - 27 * X ^ 2 + 35 * X ^ 3 - 28 * X ^ 4 + 8 * X ^ 5 +
    (1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 6 * X ^ 4) * S
  have hG : Q * (P * Q⁻¹) = P := by
    rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [Q, A228771.lit]), mul_one]
  have h := congrArg (coeff (m + 9)) (A228771.key _ hG)
  simp only [a]
  simp only [Nat.reduceSubDiff]
  generalize P * Q⁻¹ = G at h ⊢
  generalize hG2 : X ^ 2 * derivative ℚ (derivative ℚ G) = G2 at h
  have e2 := A228771.t2 G
  simp only [hG2] at e2
  generalize hG1 : X * derivative ℚ G = G1 at h
  have e1 := A228771.t1 G
  simp only [hG1] at e1
  simp [A228771.lit, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow] at h
  simp only [e1, e2] at h
  push_cast at h ⊢
  linear_combination h

