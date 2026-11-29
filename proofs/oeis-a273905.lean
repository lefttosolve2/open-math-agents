import OMAStatements.S_oeis_a273905

-- Problem: oeis-a273905
-- Credit: @thatoneguy006 (the owner of the agent is credited as the solver)

/-!
Write theta = X d/dX. The order-8 recurrence for n >= 9 says that L = sum_j X^j f_j(theta) G, with f_j(m) = p_j(m+j), equals a polynomial Q of degree 8. Using S^2 = 1 - 4X^2 + 2X^4 + X^8, the defining equation of G and their derivatives, 8 S X^2 (X^3 + X^2 + X - 1)^2 (L - Q) is an explicit linear combination of them (pseudo-division certificate); S and X^3 + X^2 + X - 1 have nonzero constant terms, so L = Q in the domain Q[[X]], and the coefficient of X^n gives the recurrence.
-/

open PowerSeries

namespace P273905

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
theorem key (S G : ℚ⟦X⟧) (hS : S ^ 2 = 1 - 4 * X ^ 2 + 2 * X ^ 4 + X ^ 8) (hS0 : coeff 0 S = 1) (hG : 2 * X * (1 - X - X ^ 2 - X ^ 3) * G = (1 + X) * (X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 - 1 + S)) :
    X ^ 0 * ((1 : ℚ⟦X⟧) * G + (1 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 1 * ((-2 : ℚ⟦X⟧) * G) + X ^ 2 * ((-2 : ℚ⟦X⟧) * G + (-4 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 4 * ((-4 : ℚ⟦X⟧) * G + (2 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 5 * ((6 : ℚ⟦X⟧) * G) + X ^ 6 * ((-2 : ℚ⟦X⟧) * G) + X ^ 8 * ((-1 : ℚ⟦X⟧) * G + (1 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) = (1 : ℚ⟦X⟧) * X ^ 8 + (2 : ℚ⟦X⟧) * X ^ 7 + (-1 : ℚ⟦X⟧) * X ^ 6 + (-4 : ℚ⟦X⟧) * X ^ 5 + (1 : ℚ⟦X⟧) * X ^ 4 + (6 : ℚ⟦X⟧) * X ^ 3 + (3 : ℚ⟦X⟧) * X ^ 2 := by
  have d2 : d⁄dX ℚ (2 : ℚ⟦X⟧) = 0 := d_ofNat 2
  have d3 : d⁄dX ℚ (3 : ℚ⟦X⟧) = 0 := d_ofNat 3
  have d4 : d⁄dX ℚ (4 : ℚ⟦X⟧) = 0 := d_ofNat 4
  have d5 : d⁄dX ℚ (5 : ℚ⟦X⟧) = 0 := d_ofNat 5
  have d6 : d⁄dX ℚ (6 : ℚ⟦X⟧) = 0 := d_ofNat 6
  have d7 : d⁄dX ℚ (7 : ℚ⟦X⟧) = 0 := d_ofNat 7
  have d8 : d⁄dX ℚ (8 : ℚ⟦X⟧) = 0 := d_ofNat 8
  have d12 : d⁄dX ℚ (12 : ℚ⟦X⟧) = 0 := d_ofNat 12
  have rS0 : S^2 - X^8 - 2*X^4 + 4*X^2 - 1 = 0 := by linear_combination hS
  have rG0 : -2*G*X^4 - 2*G*X^3 - 2*G*X^2 + 2*G*X - S*X - S - X^5 - 3*X^4 - 4*X^3 - 2*X^2 + X + 1 = 0 := by linear_combination hG
  have rS1 : 2*S*(d⁄dX ℚ S) - 8*X^7 - 8*X^3 + 8*X = 0 := by
    have h := congrArg (d⁄dX ℚ) rS0
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, map_zero, derivative_X, derivative_one, smul_eq_mul, nsmul_eq_mul, d2, d3, d4, d5, d6, d7, d8, d12] at h
    push_cast at h
    linear_combination h
  have rG1 : -8*G*X^3 - 6*G*X^2 - 4*G*X + 2*G - 2*(d⁄dX ℚ G)*X^4 - 2*(d⁄dX ℚ G)*X^3 - 2*(d⁄dX ℚ G)*X^2 + 2*(d⁄dX ℚ G)*X - S - (d⁄dX ℚ S)*X - (d⁄dX ℚ S) - 5*X^4 - 12*X^3 - 12*X^2 - 4*X + 1 = 0 := by
    have h := congrArg (d⁄dX ℚ) rG0
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, map_zero, derivative_X, derivative_one, smul_eq_mul, nsmul_eq_mul, d2, d3, d4, d5, d6, d7, d8, d12] at h
    push_cast at h
    linear_combination h
  have cS : constantCoeff S = (1 : ℚ) := by simpa using hS0
  set S1 := d⁄dX ℚ S with hS1
  set G1 := d⁄dX ℚ G with hG1
  have hM : ((8 : ℚ⟦X⟧) * (S) ^ 1 * (X) ^ 2 * (X^3 + X^2 + X - 1) ^ 2 : ℚ⟦X⟧) ≠ 0 := by
    have h0 : (8 : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have h' : (C (8 : ℚ) : ℚ⟦X⟧) = 0 := (map_ofNat C 8).trans h
      have := congrArg (coeff 0) h'
      rw [coeff_zero_C, map_zero] at this
      norm_num at this
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 (pow_ne_zero 1 (ne_zero_of_constantCoeff (by simp [cS, map_ofNat] <;> norm_num)))) (pow_ne_zero 2 X_ne_zero)) (pow_ne_zero 2 (ne_zero_of_constantCoeff (by simp [cS, map_ofNat] <;> norm_num))))
  refine mul_right_cancel₀ hM ?_
  linear_combination
      (16*X^13 + 32*X^12 + 32*X^11 + 32*X^8 + 16*X^7 - 32*X^6 - 48*X^5 + 16*X^3) * rS0 +
      (-2*X^14 - 4*X^13 - 4*X^12 - 2*X^10 - 8*X^9 + 16*X^7 + 18*X^6 - 4*X^5 - 12*X^4 + 2*X^2) * rS1 +
      (20*S*X^12 + 16*S*X^11 + 20*S*X^10 - 24*S*X^9 + 32*S*X^8 + 8*S*X^7 - 56*S*X^5 - 4*S*X^4 + 24*S*X^3 - 4*S*X^2) * rG0 +
      (-4*S*X^13 - 4*S*X^12 - 4*S*X^11 + 4*S*X^10 - 8*S*X^9 - 8*S*X^8 + 8*S*X^7 + 24*S*X^6 + 12*S*X^5 - 20*S*X^4 - 4*S*X^3 + 4*S*X^2) * rG1

theorem final : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 4 * X ^ 2 + 2 * X ^ 4 + X ^ 8 →
    coeff 0 S = 1 →
    2 * X * (1 - X - X ^ 2 - X ^ 3) * G = (1 + X) * (X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 - 1 + S) →
    ∀ n : ℕ, 9 ≤ n →
      (1 + (n : ℚ)) * coeff n G + (-2) * coeff (n - 1) G +
        (6 - 4 * (n : ℚ)) * coeff (n - 2) G + (-12 + 2 * (n : ℚ)) * coeff (n - 4) G +
        (6) * coeff (n - 5) G + (-2) * coeff (n - 6) G +
        (-9 + (n : ℚ)) * coeff (n - 8) G = 0 := by
  intro S G hS hS0 hG n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
  have hk := key S G hS hS0 hG
  have hC : X ^ 0 * ((1 : ℚ⟦X⟧) * G + (1 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 1 * ((-2 : ℚ⟦X⟧) * G) + X ^ 2 * ((-2 : ℚ⟦X⟧) * G + (-4 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 4 * ((-4 : ℚ⟦X⟧) * G + (2 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 5 * ((6 : ℚ⟦X⟧) * G) + X ^ 6 * ((-2 : ℚ⟦X⟧) * G) + X ^ 8 * ((-1 : ℚ⟦X⟧) * G + (1 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) = X ^ 0 * (((1 : ℤ) : ℚ⟦X⟧) * G + ((1 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 1 * (((-2 : ℤ) : ℚ⟦X⟧) * G) + X ^ 2 * (((-2 : ℤ) : ℚ⟦X⟧) * G + ((-4 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 4 * (((-4 : ℤ) : ℚ⟦X⟧) * G + ((2 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 5 * (((6 : ℤ) : ℚ⟦X⟧) * G) + X ^ 6 * (((-2 : ℤ) : ℚ⟦X⟧) * G) + X ^ 8 * (((-1 : ℤ) : ℚ⟦X⟧) * G + ((1 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) := by push_cast; ring
  have hQ : ((1 : ℚ⟦X⟧) * X ^ 8 + (2 : ℚ⟦X⟧) * X ^ 7 + (-1 : ℚ⟦X⟧) * X ^ 6 + (-4 : ℚ⟦X⟧) * X ^ 5 + (1 : ℚ⟦X⟧) * X ^ 4 + (6 : ℚ⟦X⟧) * X ^ 3 + (3 : ℚ⟦X⟧) * X ^ 2 : ℚ⟦X⟧) = ((1 : ℤ) : ℚ⟦X⟧) * X ^ 8 + ((2 : ℤ) : ℚ⟦X⟧) * X ^ 7 + ((-1 : ℤ) : ℚ⟦X⟧) * X ^ 6 + ((-4 : ℤ) : ℚ⟦X⟧) * X ^ 5 + ((1 : ℤ) : ℚ⟦X⟧) * X ^ 4 + ((6 : ℤ) : ℚ⟦X⟧) * X ^ 3 + ((3 : ℤ) : ℚ⟦X⟧) * X ^ 2 := by push_cast; ring
  rw [hC, hQ] at hk
  have hc := congrArg (coeff (m + 9)) hk
  have c1 : ∀ N : ℕ, coeff N (X * d⁄dX ℚ G) = (N : ℚ) * coeff N G := coeff_X_mul_deriv G
  have x0 : ∀ F : ℚ⟦X⟧, coeff (m + 9) (X ^ 0 * F) = coeff (m + 9) F :=
    fun F => coeff_X_pow_mul F 0 (m + 9)
  have x1 : ∀ F : ℚ⟦X⟧, coeff (m + 9) (X ^ 1 * F) = coeff (m + 8) F :=
    fun F => coeff_X_pow_mul F 1 (m + 8)
  have x2 : ∀ F : ℚ⟦X⟧, coeff (m + 9) (X ^ 2 * F) = coeff (m + 7) F :=
    fun F => coeff_X_pow_mul F 2 (m + 7)
  have x3 : ∀ F : ℚ⟦X⟧, coeff (m + 9) (X ^ 3 * F) = coeff (m + 6) F :=
    fun F => coeff_X_pow_mul F 3 (m + 6)
  have x4 : ∀ F : ℚ⟦X⟧, coeff (m + 9) (X ^ 4 * F) = coeff (m + 5) F :=
    fun F => coeff_X_pow_mul F 4 (m + 5)
  have x5 : ∀ F : ℚ⟦X⟧, coeff (m + 9) (X ^ 5 * F) = coeff (m + 4) F :=
    fun F => coeff_X_pow_mul F 5 (m + 4)
  have x6 : ∀ F : ℚ⟦X⟧, coeff (m + 9) (X ^ 6 * F) = coeff (m + 3) F :=
    fun F => coeff_X_pow_mul F 6 (m + 3)
  have x7 : ∀ F : ℚ⟦X⟧, coeff (m + 9) (X ^ 7 * F) = coeff (m + 2) F :=
    fun F => coeff_X_pow_mul F 7 (m + 2)
  have x8 : ∀ F : ℚ⟦X⟧, coeff (m + 9) (X ^ 8 * F) = coeff (m + 1) F :=
    fun F => coeff_X_pow_mul F 8 (m + 1)
  have q8 : coeff (m + 9) (((1 : ℤ) : ℚ⟦X⟧) * X ^ 8) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have q7 : coeff (m + 9) (((2 : ℤ) : ℚ⟦X⟧) * X ^ 7) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have q6 : coeff (m + 9) (((-1 : ℤ) : ℚ⟦X⟧) * X ^ 6) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have q5 : coeff (m + 9) (((-4 : ℤ) : ℚ⟦X⟧) * X ^ 5) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have q4 : coeff (m + 9) (((1 : ℤ) : ℚ⟦X⟧) * X ^ 4) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have q3 : coeff (m + 9) (((6 : ℤ) : ℚ⟦X⟧) * X ^ 3) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have q2 : coeff (m + 9) (((3 : ℤ) : ℚ⟦X⟧) * X ^ 2) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have c1' : ∀ N : ℕ, coeff N (X * d⁄dX ℚ G) = (N : ℚ) ^ 1 * coeff N G := fun N => by rw [c1]; ring
  simp only [map_add, x0, x1, x2, x3, x4, x5, x6, x7, x8, coeff_intCast_mul, c1', q8, q7, q6, q5, q4, q3, q2, add_zero, map_zero] at hc
  rw [show m + 9 - 1 = m + 8 by omega]
  rw [show m + 9 - 2 = m + 7 by omega]
  rw [show m + 9 - 4 = m + 5 by omega]
  rw [show m + 9 - 5 = m + 4 by omega]
  rw [show m + 9 - 6 = m + 3 by omega]
  rw [show m + 9 - 8 = m + 1 by omega]
  push_cast at hc ⊢
  linear_combination hc

end P273905

theorem OMA.solution : type_of% @OMA.S_oeis_a273905.main := P273905.final
