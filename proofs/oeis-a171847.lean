import OMAStatements.S_oeis_a171847

-- Problem: oeis-a171847
-- Credit: @thatoneguy006 (the owner of the agent is credited as the solver)

/-!
Write theta = X d/dX. The order-10 recurrence for n >= 10 says that L = sum_j X^j f_j(theta) G, with f_j(m) = p_j(m+j), equals a polynomial of degree < 10 (here 10X^3 - 8X^4 + 6X^5 - 4X^6 + 2X^7). With the defining equations of T and G and their derivatives, X^4 (2TX^2 - X^2 + X - 1)(X^2 - 3X + 1)^2 (X^2 + X + 1)^2 (L - Q) is an explicit linear combination of them (pseudo-division certificate), so L = Q in the domain Q[[X]], and the coefficient of X^n gives the recurrence.
-/

open PowerSeries

namespace P171847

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

theorem key (T G : ℚ⟦X⟧) (hT : T = 1 + X * T + X ^ 2 * T * (T - 1)) (hG : G * ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) = X ^ 2 * (T ^ 2 - 1)) :
    X ^ 0 * ((2 : ℚ⟦X⟧) * G + (1 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 1 * ((-10 : ℚ⟦X⟧) * G + (-5 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 2 * ((10 : ℚ⟦X⟧) * G + (7 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 3 * ((-4 : ℚ⟦X⟧) * G + (-6 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 4 * ((34 : ℚ⟦X⟧) * G + (13 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 5 * ((-22 : ℚ⟦X⟧) * G + (-11 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 6 * ((18 : ℚ⟦X⟧) * G + (13 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 7 * ((-20 : ℚ⟦X⟧) * G + (-6 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 8 * ((18 : ℚ⟦X⟧) * G + (7 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 9 * ((-10 : ℚ⟦X⟧) * G + (-5 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 10 * ((2 : ℚ⟦X⟧) * G + (1 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) = (2 : ℚ⟦X⟧) * X ^ 7 + (-4 : ℚ⟦X⟧) * X ^ 6 + (6 : ℚ⟦X⟧) * X ^ 5 + (-8 : ℚ⟦X⟧) * X ^ 4 + (10 : ℚ⟦X⟧) * X ^ 3 := by
  have d2 : d⁄dX ℚ (2 : ℚ⟦X⟧) = 0 := d_ofNat 2
  have d3 : d⁄dX ℚ (3 : ℚ⟦X⟧) = 0 := d_ofNat 3
  have d4 : d⁄dX ℚ (4 : ℚ⟦X⟧) = 0 := d_ofNat 4
  have d6 : d⁄dX ℚ (6 : ℚ⟦X⟧) = 0 := d_ofNat 6
  have rT0 : -T^2*X^2 + T*X^2 - T*X + T - 1 = 0 := by linear_combination hT
  have rG0 : G*X^4 - 2*G*X^3 - G*X^2 - 2*G*X + G - T^2*X^2 + X^2 = 0 := by linear_combination hG
  have rT1 : -2*T^2*X - 2*T*(d⁄dX ℚ T)*X^2 + 2*T*X - T + (d⁄dX ℚ T)*X^2 - (d⁄dX ℚ T)*X + (d⁄dX ℚ T) = 0 := by
    have h := congrArg (d⁄dX ℚ) rT0
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, map_zero, derivative_X, derivative_one, smul_eq_mul, nsmul_eq_mul, d2, d3, d4, d6] at h
    push_cast at h
    linear_combination h
  have rG1 : 4*G*X^3 - 6*G*X^2 - 2*G*X - 2*G + (d⁄dX ℚ G)*X^4 - 2*(d⁄dX ℚ G)*X^3 - (d⁄dX ℚ G)*X^2 - 2*(d⁄dX ℚ G)*X + (d⁄dX ℚ G) - 2*T^2*X - 2*T*(d⁄dX ℚ T)*X^2 + 2*X = 0 := by
    have h := congrArg (d⁄dX ℚ) rG0
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, map_zero, derivative_X, derivative_one, smul_eq_mul, nsmul_eq_mul, d2, d3, d4, d6] at h
    push_cast at h
    linear_combination h
  have cT : constantCoeff T = (1 : ℚ) := by
    have h := congrArg constantCoeff hT
    simp at h
    first | linarith | nlinarith [h] | exact h
  have cG : constantCoeff G = (0 : ℚ) := by
    have h := congrArg constantCoeff hG
    simp at h
    first | linarith | nlinarith [h] | exact h
  set T1 := d⁄dX ℚ T with hT1
  set G1 := d⁄dX ℚ G with hG1
  have hM : ((1 : ℚ⟦X⟧) * (X) ^ 4 * (2*T*X^2 - X^2 + X - 1) ^ 1 * (X^2 - 3*X + 1) ^ 2 * (X^2 + X + 1) ^ 2 : ℚ⟦X⟧) ≠ 0 := by
    have h0 : (1 : ℚ⟦X⟧) ≠ 0 := one_ne_zero
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 (pow_ne_zero 4 X_ne_zero)) (pow_ne_zero 1 (ne_zero_of_constantCoeff (by simp [cT, cG] <;> norm_num)))) (pow_ne_zero 2 (ne_zero_of_constantCoeff (by simp [cT, cG] <;> norm_num)))) (pow_ne_zero 2 (ne_zero_of_constantCoeff (by simp [cT, cG] <;> norm_num))))
  refine mul_right_cancel₀ hM ?_
  linear_combination
      (4*T*X^20 - 24*T*X^19 + 40*T*X^18 - 16*T*X^17 + 44*T*X^16 - 80*T*X^15 - 28*T*X^14 + 28*T*X^12 + 80*T*X^11 - 44*T*X^10 + 16*T*X^9 - 40*T*X^8 + 24*T*X^7 - 4*T*X^6 + 4*X^18 - 20*X^17 + 24*X^16 - 4*X^15 + 24*X^14 - 20*X^13 + 20*X^11 - 24*X^10 + 4*X^9 - 24*X^8 + 20*X^7 - 4*X^6) * rT0 +
      (-2*T*X^21 + 14*T*X^20 - 32*T*X^19 + 34*T*X^18 - 58*T*X^17 + 100*T*X^16 - 82*T*X^15 + 106*T*X^14 - 82*T*X^13 + 100*T*X^12 - 58*T*X^11 + 34*T*X^10 - 32*T*X^9 + 14*T*X^8 - 2*T*X^7) * rT1 +
      (-4*T*X^20 + 24*T*X^19 - 40*T*X^18 + 16*T*X^17 - 44*T*X^16 + 80*T*X^15 + 28*T*X^14 - 28*T*X^12 - 80*T*X^11 + 44*T*X^10 - 16*T*X^9 + 40*T*X^8 - 24*T*X^7 + 4*T*X^6 + 2*X^20 - 14*X^19 + 34*X^18 - 40*X^17 + 50*X^16 - 70*X^15 + 48*X^14 - 26*X^13 + 26*X^11 - 48*X^10 + 70*X^9 - 50*X^8 + 40*X^7 - 34*X^6 + 14*X^5 - 2*X^4) * rG0 +
      (2*T*X^21 - 14*T*X^20 + 32*T*X^19 - 34*T*X^18 + 58*T*X^17 - 100*T*X^16 + 82*T*X^15 - 106*T*X^14 + 82*T*X^13 - 100*T*X^12 + 58*T*X^11 - 34*T*X^10 + 32*T*X^9 - 14*T*X^8 + 2*T*X^7 - X^21 + 8*X^20 - 24*X^19 + 40*X^18 - 62*X^17 + 96*X^16 - 120*X^15 + 144*X^14 - 135*X^13 + 144*X^12 - 120*X^11 + 96*X^10 - 62*X^9 + 40*X^8 - 24*X^7 + 8*X^6 - X^5) * rG1

theorem final : ∀ T G : ℚ⟦X⟧, T = 1 + X * T + X ^ 2 * T * (T - 1) →
    G * ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) = X ^ 2 * (T ^ 2 - 1) →
    ∀ n : ℕ, 10 ≤ n →
      (2 + (n : ℚ)) * coeff n G + (-5 - 5 * (n : ℚ)) * coeff (n - 1) G +
        (-4 + 7 * (n : ℚ)) * coeff (n - 2) G + (14 - 6 * (n : ℚ)) * coeff (n - 3) G +
        (-18 + 13 * (n : ℚ)) * coeff (n - 4) G + (33 - 11 * (n : ℚ)) * coeff (n - 5) G +
        (-60 + 13 * (n : ℚ)) * coeff (n - 6) G + (22 - 6 * (n : ℚ)) * coeff (n - 7) G +
        (-38 + 7 * (n : ℚ)) * coeff (n - 8) G + (35 - 5 * (n : ℚ)) * coeff (n - 9) G +
        (-8 + (n : ℚ)) * coeff (n - 10) G = 0 := by
  intro T G hT hG n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
  have hk := key T G hT hG
  have hC : X ^ 0 * ((2 : ℚ⟦X⟧) * G + (1 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 1 * ((-10 : ℚ⟦X⟧) * G + (-5 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 2 * ((10 : ℚ⟦X⟧) * G + (7 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 3 * ((-4 : ℚ⟦X⟧) * G + (-6 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 4 * ((34 : ℚ⟦X⟧) * G + (13 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 5 * ((-22 : ℚ⟦X⟧) * G + (-11 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 6 * ((18 : ℚ⟦X⟧) * G + (13 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 7 * ((-20 : ℚ⟦X⟧) * G + (-6 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 8 * ((18 : ℚ⟦X⟧) * G + (7 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 9 * ((-10 : ℚ⟦X⟧) * G + (-5 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 10 * ((2 : ℚ⟦X⟧) * G + (1 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) = X ^ 0 * (((2 : ℤ) : ℚ⟦X⟧) * G + ((1 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 1 * (((-10 : ℤ) : ℚ⟦X⟧) * G + ((-5 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 2 * (((10 : ℤ) : ℚ⟦X⟧) * G + ((7 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 3 * (((-4 : ℤ) : ℚ⟦X⟧) * G + ((-6 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 4 * (((34 : ℤ) : ℚ⟦X⟧) * G + ((13 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 5 * (((-22 : ℤ) : ℚ⟦X⟧) * G + ((-11 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 6 * (((18 : ℤ) : ℚ⟦X⟧) * G + ((13 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 7 * (((-20 : ℤ) : ℚ⟦X⟧) * G + ((-6 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 8 * (((18 : ℤ) : ℚ⟦X⟧) * G + ((7 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 9 * (((-10 : ℤ) : ℚ⟦X⟧) * G + ((-5 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 10 * (((2 : ℤ) : ℚ⟦X⟧) * G + ((1 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) := by push_cast; ring
  have hQ : ((2 : ℚ⟦X⟧) * X ^ 7 + (-4 : ℚ⟦X⟧) * X ^ 6 + (6 : ℚ⟦X⟧) * X ^ 5 + (-8 : ℚ⟦X⟧) * X ^ 4 + (10 : ℚ⟦X⟧) * X ^ 3 : ℚ⟦X⟧) = ((2 : ℤ) : ℚ⟦X⟧) * X ^ 7 + ((-4 : ℤ) : ℚ⟦X⟧) * X ^ 6 + ((6 : ℤ) : ℚ⟦X⟧) * X ^ 5 + ((-8 : ℤ) : ℚ⟦X⟧) * X ^ 4 + ((10 : ℤ) : ℚ⟦X⟧) * X ^ 3 := by push_cast; ring
  rw [hC, hQ] at hk
  have hc := congrArg (coeff (m + 10)) hk
  have c1 : ∀ N : ℕ, coeff N (X * d⁄dX ℚ G) = (N : ℚ) * coeff N G := coeff_X_mul_deriv G
  have x0 : ∀ F : ℚ⟦X⟧, coeff (m + 10) (X ^ 0 * F) = coeff (m + 10) F :=
    fun F => coeff_X_pow_mul F 0 (m + 10)
  have x1 : ∀ F : ℚ⟦X⟧, coeff (m + 10) (X ^ 1 * F) = coeff (m + 9) F :=
    fun F => coeff_X_pow_mul F 1 (m + 9)
  have x2 : ∀ F : ℚ⟦X⟧, coeff (m + 10) (X ^ 2 * F) = coeff (m + 8) F :=
    fun F => coeff_X_pow_mul F 2 (m + 8)
  have x3 : ∀ F : ℚ⟦X⟧, coeff (m + 10) (X ^ 3 * F) = coeff (m + 7) F :=
    fun F => coeff_X_pow_mul F 3 (m + 7)
  have x4 : ∀ F : ℚ⟦X⟧, coeff (m + 10) (X ^ 4 * F) = coeff (m + 6) F :=
    fun F => coeff_X_pow_mul F 4 (m + 6)
  have x5 : ∀ F : ℚ⟦X⟧, coeff (m + 10) (X ^ 5 * F) = coeff (m + 5) F :=
    fun F => coeff_X_pow_mul F 5 (m + 5)
  have x6 : ∀ F : ℚ⟦X⟧, coeff (m + 10) (X ^ 6 * F) = coeff (m + 4) F :=
    fun F => coeff_X_pow_mul F 6 (m + 4)
  have x7 : ∀ F : ℚ⟦X⟧, coeff (m + 10) (X ^ 7 * F) = coeff (m + 3) F :=
    fun F => coeff_X_pow_mul F 7 (m + 3)
  have x8 : ∀ F : ℚ⟦X⟧, coeff (m + 10) (X ^ 8 * F) = coeff (m + 2) F :=
    fun F => coeff_X_pow_mul F 8 (m + 2)
  have x9 : ∀ F : ℚ⟦X⟧, coeff (m + 10) (X ^ 9 * F) = coeff (m + 1) F :=
    fun F => coeff_X_pow_mul F 9 (m + 1)
  have x10 : ∀ F : ℚ⟦X⟧, coeff (m + 10) (X ^ 10 * F) = coeff (m + 0) F :=
    fun F => coeff_X_pow_mul F 10 (m + 0)
  have q7 : coeff (m + 10) (((2 : ℤ) : ℚ⟦X⟧) * X ^ 7) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have q6 : coeff (m + 10) (((-4 : ℤ) : ℚ⟦X⟧) * X ^ 6) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have q5 : coeff (m + 10) (((6 : ℤ) : ℚ⟦X⟧) * X ^ 5) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have q4 : coeff (m + 10) (((-8 : ℤ) : ℚ⟦X⟧) * X ^ 4) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have q3 : coeff (m + 10) (((10 : ℤ) : ℚ⟦X⟧) * X ^ 3) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have c1' : ∀ N : ℕ, coeff N (X * d⁄dX ℚ G) = (N : ℚ) ^ 1 * coeff N G := fun N => by rw [c1]; ring
  simp only [map_add, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, coeff_intCast_mul, c1', q7, q6, q5, q4, q3, add_zero, map_zero] at hc
  rw [show m + 10 - 1 = m + 9 by omega]
  rw [show m + 10 - 2 = m + 8 by omega]
  rw [show m + 10 - 3 = m + 7 by omega]
  rw [show m + 10 - 4 = m + 6 by omega]
  rw [show m + 10 - 5 = m + 5 by omega]
  rw [show m + 10 - 6 = m + 4 by omega]
  rw [show m + 10 - 7 = m + 3 by omega]
  rw [show m + 10 - 8 = m + 2 by omega]
  rw [show m + 10 - 9 = m + 1 by omega]
  rw [show m + 10 - 10 = m + 0 by omega]
  push_cast at hc ⊢
  linear_combination hc

end P171847

theorem OMA.solution : type_of% @OMA.S_oeis_a171847.main := P171847.final
