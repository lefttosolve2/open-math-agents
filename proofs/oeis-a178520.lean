import OMAStatements.S_oeis_a178520

-- Problem: oeis-a178520
-- Credit: @thatoneguy006 (the owner of the agent is credited as the solver)

/-!
Write theta = X d/dX. The order-8 recurrence for n >= 8 says that L = sum_j X^j f_j(theta) G, with f_j(m) = p_j(m+j), equals a polynomial Q of degree 7. Using (G + X^2)(1 - XG) = 1 and its derivative, X (2GX + X^3 - 1) (L - Q) is an explicit linear combination of the two identities (pseudo-division certificate); 2GX + X^3 - 1 has constant term -1, so L = Q in the domain Q[[X]], and the coefficient of X^n gives the recurrence.
-/

open PowerSeries

namespace P178520

lemma d_ofNat (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := by
  rw [show (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k : ℚ) from (map_ofNat C k).symm]
  exact derivative_C

lemma ne_zero_of_constantCoeff {f : ℚ⟦X⟧} (h : constantCoeff f ≠ 0) : f ≠ 0 := by
  intro hf; rw [hf, map_zero] at h; exact h rfl

lemma coeff_X_mul_deriv (f : ℚ⟦X⟧) (k : ℕ) :
    coeff k (X * d⁄dX ℚ f) = (k : ℚ) * coeff k f := by
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_succ_X_mul, coeff_derivative]
    push_cast; ring

lemma coeff_intCast_mul (c : ℤ) (f : ℚ⟦X⟧) (k : ℕ) :
    coeff k ((c : ℚ⟦X⟧) * f) = (c : ℚ) * coeff k f := by
  rw [← map_intCast (C : ℚ →+* ℚ⟦X⟧) c, coeff_C_mul]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
theorem key (G : ℚ⟦X⟧) (hG : (G + X ^ 2) * (1 - X * G) = 1) :
    X ^ 0 * ((1 : ℚ⟦X⟧) * G + (1 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 1 * ((3 : ℚ⟦X⟧) * G + (1 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 2 * ((11 : ℚ⟦X⟧) * G + (1 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 3 * ((-43 : ℚ⟦X⟧) * G + (-82 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 4 * ((-5 : ℚ⟦X⟧) * G + (10 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 5 * ((-21 : ℚ⟦X⟧) * G + (42 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 6 * ((-2 : ℚ⟦X⟧) * G + (1 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 7 * ((-10 : ℚ⟦X⟧) * G + (5 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 8 * ((-42 : ℚ⟦X⟧) * G + (21 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) = (-63 : ℚ⟦X⟧) * X ^ 7 + (-15 : ℚ⟦X⟧) * X ^ 6 + (102 : ℚ⟦X⟧) * X ^ 5 + (-38 : ℚ⟦X⟧) * X ^ 4 + (-10 : ℚ⟦X⟧) * X ^ 3 + (18 : ℚ⟦X⟧) * X ^ 2 + (5 : ℚ⟦X⟧) * X ^ 1 + (1 : ℚ⟦X⟧) * X ^ 0 := by
  have d2 : d⁄dX ℚ (2 : ℚ⟦X⟧) = 0 := d_ofNat 2
  have d3 : d⁄dX ℚ (3 : ℚ⟦X⟧) = 0 := d_ofNat 3
  have rG0 : -G^2*X - G*X^3 + G + X^2 - 1 = 0 := by linear_combination hG
  have rG1 : -G^2 - 2*G*(d⁄dX ℚ G)*X - 3*G*X^2 - (d⁄dX ℚ G)*X^3 + (d⁄dX ℚ G) + 2*X = 0 := by
    have h := congrArg (d⁄dX ℚ) rG0
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, map_zero, derivative_X, derivative_one, smul_eq_mul, nsmul_eq_mul, d2, d3] at h
    push_cast at h
    linear_combination h
  have cG : constantCoeff G = (1 : ℚ) := by
    have h := congrArg constantCoeff hG
    simp [map_ofNat] at h
    first | linarith | nlinarith [h] | exact h
  set G1 := d⁄dX ℚ G with hG1
  have hM : ((1 : ℚ⟦X⟧) * (X) ^ 1 * (2*G*X + X^3 - 1) ^ 1 : ℚ⟦X⟧) ≠ 0 := by
    have h0 : (1 : ℚ⟦X⟧) ≠ 0 := one_ne_zero
    exact (mul_ne_zero (mul_ne_zero h0 (pow_ne_zero 1 X_ne_zero)) (pow_ne_zero 1 (ne_zero_of_constantCoeff (by simp [cG, map_ofNat] <;> norm_num))))
  refine mul_right_cancel₀ hM ?_
  linear_combination
      (105*X^9 + 25*X^8 + 5*X^7 + 84*X^6 + 20*X^5 + 4*X^4 - 21*X^3 - 5*X^2 - X) * rG0 +
      (-21*X^10 - 5*X^9 - X^8 - 42*X^7 - 10*X^6 + 82*X^5 - X^4 - X^3 - X^2) * rG1

theorem final : ∀ G : ℚ⟦X⟧, (G + X ^ 2) * (1 - X * G) = 1 →
    ∀ n : ℕ, 8 ≤ n →
      (1 + (n : ℚ)) * coeff n G + (2 + (n : ℚ)) * coeff (n - 1) G +
        (9 + (n : ℚ)) * coeff (n - 2) G + (203 - 82 * (n : ℚ)) * coeff (n - 3) G +
        (-45 + 10 * (n : ℚ)) * coeff (n - 4) G + (-231 + 42 * (n : ℚ)) * coeff (n - 5) G +
        (-8 + (n : ℚ)) * coeff (n - 6) G + (-45 + 5 * (n : ℚ)) * coeff (n - 7) G +
        (-210 + 21 * (n : ℚ)) * coeff (n - 8) G = 0 := by
  intro G hG n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  have hk := key G hG
  have hC : X ^ 0 * ((1 : ℚ⟦X⟧) * G + (1 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 1 * ((3 : ℚ⟦X⟧) * G + (1 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 2 * ((11 : ℚ⟦X⟧) * G + (1 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 3 * ((-43 : ℚ⟦X⟧) * G + (-82 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 4 * ((-5 : ℚ⟦X⟧) * G + (10 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 5 * ((-21 : ℚ⟦X⟧) * G + (42 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 6 * ((-2 : ℚ⟦X⟧) * G + (1 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 7 * ((-10 : ℚ⟦X⟧) * G + (5 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 8 * ((-42 : ℚ⟦X⟧) * G + (21 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) = X ^ 0 * (((1 : ℤ) : ℚ⟦X⟧) * G + ((1 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 1 * (((3 : ℤ) : ℚ⟦X⟧) * G + ((1 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 2 * (((11 : ℤ) : ℚ⟦X⟧) * G + ((1 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 3 * (((-43 : ℤ) : ℚ⟦X⟧) * G + ((-82 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 4 * (((-5 : ℤ) : ℚ⟦X⟧) * G + ((10 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 5 * (((-21 : ℤ) : ℚ⟦X⟧) * G + ((42 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 6 * (((-2 : ℤ) : ℚ⟦X⟧) * G + ((1 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 7 * (((-10 : ℤ) : ℚ⟦X⟧) * G + ((5 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 8 * (((-42 : ℤ) : ℚ⟦X⟧) * G + ((21 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) := by push_cast; ring
  have hQ : ((-63 : ℚ⟦X⟧) * X ^ 7 + (-15 : ℚ⟦X⟧) * X ^ 6 + (102 : ℚ⟦X⟧) * X ^ 5 + (-38 : ℚ⟦X⟧) * X ^ 4 + (-10 : ℚ⟦X⟧) * X ^ 3 + (18 : ℚ⟦X⟧) * X ^ 2 + (5 : ℚ⟦X⟧) * X ^ 1 + (1 : ℚ⟦X⟧) * X ^ 0 : ℚ⟦X⟧) = ((-63 : ℤ) : ℚ⟦X⟧) * X ^ 7 + ((-15 : ℤ) : ℚ⟦X⟧) * X ^ 6 + ((102 : ℤ) : ℚ⟦X⟧) * X ^ 5 + ((-38 : ℤ) : ℚ⟦X⟧) * X ^ 4 + ((-10 : ℤ) : ℚ⟦X⟧) * X ^ 3 + ((18 : ℤ) : ℚ⟦X⟧) * X ^ 2 + ((5 : ℤ) : ℚ⟦X⟧) * X ^ 1 + ((1 : ℤ) : ℚ⟦X⟧) * X ^ 0 := by push_cast; ring
  rw [hC, hQ] at hk
  have hc := congrArg (coeff (m + 8)) hk
  have c1 : ∀ N : ℕ, coeff N (X * d⁄dX ℚ G) = (N : ℚ) * coeff N G := coeff_X_mul_deriv G
  have x0 : ∀ F : ℚ⟦X⟧, coeff (m + 8) (X ^ 0 * F) = coeff (m + 8) F :=
    fun F => coeff_X_pow_mul F 0 (m + 8)
  have x1 : ∀ F : ℚ⟦X⟧, coeff (m + 8) (X ^ 1 * F) = coeff (m + 7) F :=
    fun F => coeff_X_pow_mul F 1 (m + 7)
  have x2 : ∀ F : ℚ⟦X⟧, coeff (m + 8) (X ^ 2 * F) = coeff (m + 6) F :=
    fun F => coeff_X_pow_mul F 2 (m + 6)
  have x3 : ∀ F : ℚ⟦X⟧, coeff (m + 8) (X ^ 3 * F) = coeff (m + 5) F :=
    fun F => coeff_X_pow_mul F 3 (m + 5)
  have x4 : ∀ F : ℚ⟦X⟧, coeff (m + 8) (X ^ 4 * F) = coeff (m + 4) F :=
    fun F => coeff_X_pow_mul F 4 (m + 4)
  have x5 : ∀ F : ℚ⟦X⟧, coeff (m + 8) (X ^ 5 * F) = coeff (m + 3) F :=
    fun F => coeff_X_pow_mul F 5 (m + 3)
  have x6 : ∀ F : ℚ⟦X⟧, coeff (m + 8) (X ^ 6 * F) = coeff (m + 2) F :=
    fun F => coeff_X_pow_mul F 6 (m + 2)
  have x7 : ∀ F : ℚ⟦X⟧, coeff (m + 8) (X ^ 7 * F) = coeff (m + 1) F :=
    fun F => coeff_X_pow_mul F 7 (m + 1)
  have x8 : ∀ F : ℚ⟦X⟧, coeff (m + 8) (X ^ 8 * F) = coeff (m + 0) F :=
    fun F => coeff_X_pow_mul F 8 (m + 0)
  have q7 : coeff (m + 8) (((-63 : ℤ) : ℚ⟦X⟧) * X ^ 7) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have q6 : coeff (m + 8) (((-15 : ℤ) : ℚ⟦X⟧) * X ^ 6) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have q5 : coeff (m + 8) (((102 : ℤ) : ℚ⟦X⟧) * X ^ 5) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have q4 : coeff (m + 8) (((-38 : ℤ) : ℚ⟦X⟧) * X ^ 4) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have q3 : coeff (m + 8) (((-10 : ℤ) : ℚ⟦X⟧) * X ^ 3) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have q2 : coeff (m + 8) (((18 : ℤ) : ℚ⟦X⟧) * X ^ 2) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have q1 : coeff (m + 8) (((5 : ℤ) : ℚ⟦X⟧) * X ^ 1) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have q0 : coeff (m + 8) (((1 : ℤ) : ℚ⟦X⟧) * X ^ 0) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have c1' : ∀ N : ℕ, coeff N (X * d⁄dX ℚ G) = (N : ℚ) ^ 1 * coeff N G := fun N => by rw [c1]; ring
  simp only [map_add, x0, x1, x2, x3, x4, x5, x6, x7, x8, coeff_intCast_mul, c1', q7, q6, q5, q4, q3, q2, q1, q0, add_zero, map_zero] at hc
  rw [show m + 8 - 1 = m + 7 by omega]
  rw [show m + 8 - 2 = m + 6 by omega]
  rw [show m + 8 - 3 = m + 5 by omega]
  rw [show m + 8 - 4 = m + 4 by omega]
  rw [show m + 8 - 5 = m + 3 by omega]
  rw [show m + 8 - 6 = m + 2 by omega]
  rw [show m + 8 - 7 = m + 1 by omega]
  rw [show m + 8 - 8 = m + 0 by omega]
  push_cast at hc ⊢
  linear_combination hc

end P178520

theorem OMA.solution : type_of% @OMA.S_oeis_a178520.main := P178520.final
