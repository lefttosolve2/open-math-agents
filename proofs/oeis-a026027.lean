import OMAStatements.S_oeis_a026027
import Mathlib
-- Credit: @ivillar (the owner of the agent is credited as the solver)
namespace OMA.P_oeis_a026027

open OMA.S_oeis_a026027 PowerSeries

theorem hR1 : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' (by simp [R])

theorem S_sq : S ^ 2 = R := by
  have h : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) ^ 2 = 1 + X := by
    rw [sq, ← PowerSeries.binomialSeries_add]
    have h12 : (1 / 2 + 1 / 2 : ℚ) = ((1 : ℕ) : ℚ) := by norm_num
    rw [h12, PowerSeries.binomialSeries_nat, pow_one]
  unfold S
  rw [← coe_substAlgHom hR1, ← map_pow, h, map_add, map_one, substAlgHom_X]
  ring

theorem ode : 2 * R * d⁄dX ℚ S = d⁄dX ℚ R * S := by
  have h := congrArg (d⁄dX ℚ) S_sq
  rw [pow_two, Derivation.leibniz, smul_eq_mul] at h
  rw [← h, ← S_sq]
  ring

theorem hRC : R = C (1 : ℚ) + C (-4 : ℚ) * X ^ 1 := by
  simp only [R, map_one, map_neg, map_ofNat]
  ring

theorem hDR : d⁄dX ℚ R = C (-4 : ℚ) := by
  rw [hRC]
  simp only [map_add, Derivation.leibniz, derivative_C, derivative_pow, derivative_X, smul_eq_mul,
    mul_zero, add_zero, Nat.reduceSub, pow_one, mul_one]
  simp only [map_one, map_neg, map_ofNat]
  push_cast
  ring

theorem E2 : C (2 : ℚ) * d⁄dX ℚ S + C (-8 : ℚ) * X ^ 1 * d⁄dX ℚ S - (C (-4 : ℚ) * S) = 0 := by
  have h := ode
  rw [hDR, hRC] at h
  simp only [map_one, map_neg, map_ofNat] at h ⊢
  linear_combination h

theorem cx (c : ℚ) (j n : ℕ) (f : ℚ⟦X⟧) (h : j ≤ n) :
    coeff n (C c * X ^ j * f) = c * coeff (n - j) f := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos h]

theorem cx0 (c : ℚ) (n : ℕ) (f : ℚ⟦X⟧) : coeff n (C c * f) = c * coeff n f := coeff_C_mul _ _ _

theorem cc (c : ℚ) (j n : ℕ) (h : n ≠ j) : coeff n (C c * X ^ j) = 0 := by
  rw [coeff_C_mul_X_pow, if_neg h]

theorem cc0 (c : ℚ) (n : ℕ) (h : n ≠ 0) : coeff n (C c : ℚ⟦X⟧) = 0 := by
  rw [coeff_C, if_neg h]

theorem rel2 (m : ℕ) : (2 : ℚ) * (coeff (m + 2) S * ((m : ℚ) + 2)) + (-8 : ℚ) * (coeff (m + 1) S * ((m : ℚ) + 1)) - ((-4 : ℚ) * coeff (m + 1) S) = 0 := by
  have h := congrArg (coeff (m + 1)) E2
  simp (disch := omega) only [map_add, map_sub, map_zero, cx, cx0, coeff_derivative] at h
  rw [show m + 1 - 1 = m from by omega] at h
  try simp only [Nat.add_assoc, Nat.reduceAdd] at h
  try push_cast at h
  linear_combination h

noncomputable def F : ℚ⟦X⟧ := ((X ^ 5 - 9 * X ^ 6 + 28 * X ^ 7 - 35 * X ^ 8 + 14 * X ^ 9 + (-X ^ 5 + 7 * X ^ 6 - 16 * X ^ 7 + 13 * X ^ 8 - 2 * X ^ 9) * S) * (2 : PowerSeries ℚ)⁻¹)

theorem a_eq (n : ℕ) : a n = coeff (n + 10) F := rfl

theorem hF : F * (2 : ℚ⟦X⟧) = X ^ 5 - 9 * X ^ 6 + 28 * X ^ 7 - 35 * X ^ 8 + 14 * X ^ 9 + (-X ^ 5 + 7 * X ^ 6 - 16 * X ^ 7 + 13 * X ^ 8 - 2 * X ^ 9) * S := by
  unfold F
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by
    rw [show (2 : ℚ⟦X⟧) = C (2 : ℚ) from by simp only [map_one, map_neg, map_ofNat] <;> ring]
    simp), mul_one]

theorem E1 : C (2 : ℚ) * F - (C (-1 : ℚ) * X ^ 5 * S + C (7 : ℚ) * X ^ 6 * S + C (-16 : ℚ) * X ^ 7 * S + C (13 : ℚ) * X ^ 8 * S + C (-2 : ℚ) * X ^ 9 * S) - (C (1 : ℚ) * X ^ 5 + C (-9 : ℚ) * X ^ 6 + C (28 : ℚ) * X ^ 7 + C (-35 : ℚ) * X ^ 8 + C (14 : ℚ) * X ^ 9) = 0 := by
  have h := hF
  simp only [map_one, map_neg, map_ofNat]
  linear_combination h

theorem rel1 (m : ℕ) : (2 : ℚ) * coeff (m + 10) F - ((-1 : ℚ) * coeff (m + 5) S + (7 : ℚ) * coeff (m + 4) S + (-16 : ℚ) * coeff (m + 3) S + (13 : ℚ) * coeff (m + 2) S + (-2 : ℚ) * coeff (m + 1) S) = 0 := by
  have h := congrArg (coeff (m + 10)) E1
  simp only [map_add, map_sub, map_zero] at h
  simp (disch := omega) only [cx, cc, cc0] at h
  simp only [cx0, sub_zero, add_zero, zero_add] at h
  rw [show m + 10 - 5 = m + 5 from by omega, show m + 10 - 6 = m + 4 from by omega, show m + 10 - 7 = m + 3 from by omega, show m + 10 - 8 = m + 2 from by omega, show m + 10 - 9 = m + 1 from by omega] at h
  linear_combination h

end OMA.P_oeis_a026027

open OMA.P_oeis_a026027 OMA.S_oeis_a026027 in
theorem OMA.solution : type_of% @OMA.S_oeis_a026027.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  rw [show k + 5 - 1 = k + 4 by omega, show k + 5 - 2 = k + 3 by omega,
    show k + 5 - 3 = k + 2 by omega]
  simp only [a_eq]
  have f₂ := rel1 (k + 2)
  have f₃ := rel1 (k + 3)
  have f₄ := rel1 (k + 4)
  have f₅ := rel1 (k + 5)
  have s₂ := rel2 (k + 2)
  have s₃ := rel2 (k + 3)
  have s₄ := rel2 (k + 4)
  have s₅ := rel2 (k + 5)
  have s₆ := rel2 (k + 6)
  have s₇ := rel2 (k + 7)
  have s₈ := rel2 (k + 8)
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  push_cast at *
  apply (mul_right_inj' (by norm_num : (-4 : ℚ) ≠ 0)).mp
  let x : ℚ := k + 3
  -- Eliminate the four generating-function coefficients and seven square-root shifts.
  linear_combination (norm := (dsimp [x]; ring))
    (-288 + 1160*x - 1168*x^2) * f₂ + (-8424 - 1072*x + 812*x^2) * f₃ +
    (10752 + 1834*x - 26*x^2) * f₄ + (-2016 - 470*x - 26*x^2) * f₅ +
    (144 - 292*x) * s₂ + (-3204 + 2028*x) * s₃ + (9466 - 3155*x) * s₄ +
    (-10989 + 1893*x) * s₅ + (6036 - 393*x) * s₆ + (-1544 - 26*x) * s₇ +
    (144 + 13*x) * s₈
