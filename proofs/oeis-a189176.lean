import OMAStatements.S_oeis_a189176

-- Problem: oeis-a189176
-- Credit: @thatoneguy006 (the owner of the agent is credited as the solver)

/-!
Write theta = X d/dX. The recurrence for n >= 3 says that L = sum_j X^j f_j(theta) G, with f_j(m) = p_j(m+j), equals Q = 1 - 2X - 5X^2. Using S^2 = 1 - 4X, the defining equation of G and their derivatives, 8 S X^2 (4X - 1)^2 (L - Q) is an explicit linear combination of them (pseudo-division certificate); S and 4X - 1 have nonzero constant terms, so L = Q in the domain Q[[X]], and the coefficient of X^n gives the recurrence.
-/

open PowerSeries

namespace P189176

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
theorem key (S G : ℚ⟦X⟧) (hS : S ^ 2 = 1 - 4 * X) (hS0 : coeff 0 S = 1) (hG : 2 * X * (1 - 4 * X) * G = 1 - 5 * X + 4 * X ^ 2 - (1 - 5 * X) * S) :
    X ^ 0 * ((1 : ℚ⟦X⟧) * G + (1 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 1 * ((-6 : ℚ⟦X⟧) * G + (-9 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 2 * ((10 : ℚ⟦X⟧) * G + (20 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) = (-5 : ℚ⟦X⟧) * X ^ 2 + (-2 : ℚ⟦X⟧) * X ^ 1 + (1 : ℚ⟦X⟧) * X ^ 0 := by
  have d2 : d⁄dX ℚ (2 : ℚ⟦X⟧) = 0 := d_ofNat 2
  have d4 : d⁄dX ℚ (4 : ℚ⟦X⟧) = 0 := d_ofNat 4
  have d5 : d⁄dX ℚ (5 : ℚ⟦X⟧) = 0 := d_ofNat 5
  have d8 : d⁄dX ℚ (8 : ℚ⟦X⟧) = 0 := d_ofNat 8
  have d16 : d⁄dX ℚ (16 : ℚ⟦X⟧) = 0 := d_ofNat 16
  have rS0 : S^2 + 4*X - 1 = 0 := by linear_combination hS
  have rG0 : -8*G*X^2 + 2*G*X - 5*S*X + S - 4*X^2 + 5*X - 1 = 0 := by linear_combination hG
  have rS1 : 2*S*(d⁄dX ℚ S) + 4 = 0 := by
    have h := congrArg (d⁄dX ℚ) rS0
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, map_zero, derivative_X, derivative_one, smul_eq_mul, nsmul_eq_mul, d2, d4, d5, d8, d16] at h
    push_cast at h
    linear_combination h
  have rG1 : -16*G*X + 2*G - 8*(d⁄dX ℚ G)*X^2 + 2*(d⁄dX ℚ G)*X - 5*S - 5*(d⁄dX ℚ S)*X + (d⁄dX ℚ S) - 8*X + 5 = 0 := by
    have h := congrArg (d⁄dX ℚ) rG0
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, map_zero, derivative_X, derivative_one, smul_eq_mul, nsmul_eq_mul, d2, d4, d5, d8, d16] at h
    push_cast at h
    linear_combination h
  have cS : constantCoeff S = (1 : ℚ) := by simpa using hS0
  set S1 := d⁄dX ℚ S with hS1
  set G1 := d⁄dX ℚ G with hG1
  have hM : ((8 : ℚ⟦X⟧) * (S) ^ 1 * (X) ^ 2 * (4*X - 1) ^ 2 : ℚ⟦X⟧) ≠ 0 := by
    have h0 : (8 : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have h' : (C (8 : ℚ) : ℚ⟦X⟧) = 0 := (map_ofNat C 8).trans h
      have := congrArg (coeff 0) h'
      rw [coeff_zero_C, map_zero] at this
      norm_num at this
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 (pow_ne_zero 1 (ne_zero_of_constantCoeff (by simp [cS, map_ofNat] <;> norm_num)))) (pow_ne_zero 2 X_ne_zero)) (pow_ne_zero 2 (ne_zero_of_constantCoeff (by simp [cS, map_ofNat] <;> norm_num))))
  refine mul_right_cancel₀ hM ?_
  linear_combination
      (800*X^5 - 520*X^4 + 112*X^3 - 8*X^2) * rS0 +
      (-800*X^6 + 720*X^5 - 242*X^4 + 36*X^3 - 2*X^2) * rS1 +
      (480*S*X^4 - 232*S*X^3 + 28*S*X^2) * rG0 +
      (-320*S*X^5 + 224*S*X^4 - 52*S*X^3 + 4*S*X^2) * rG1

theorem final : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 4 * X →
    coeff 0 S = 1 →
    2 * X * (1 - 4 * X) * G = 1 - 5 * X + 4 * X ^ 2 - (1 - 5 * X) * S →
    ∀ n : ℕ, 3 ≤ n →
      (1 + (n : ℚ)) * coeff n G + (3 - 9 * (n : ℚ)) * coeff (n - 1) G +
        (-30 + 20 * (n : ℚ)) * coeff (n - 2) G = 0 := by
  intro S G hS hS0 hG n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hk := key S G hS hS0 hG
  have hC : X ^ 0 * ((1 : ℚ⟦X⟧) * G + (1 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 1 * ((-6 : ℚ⟦X⟧) * G + (-9 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 2 * ((10 : ℚ⟦X⟧) * G + (20 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) = X ^ 0 * (((1 : ℤ) : ℚ⟦X⟧) * G + ((1 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 1 * (((-6 : ℤ) : ℚ⟦X⟧) * G + ((-9 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 2 * (((10 : ℤ) : ℚ⟦X⟧) * G + ((20 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) := by push_cast; ring
  have hQ : ((-5 : ℚ⟦X⟧) * X ^ 2 + (-2 : ℚ⟦X⟧) * X ^ 1 + (1 : ℚ⟦X⟧) * X ^ 0 : ℚ⟦X⟧) = ((-5 : ℤ) : ℚ⟦X⟧) * X ^ 2 + ((-2 : ℤ) : ℚ⟦X⟧) * X ^ 1 + ((1 : ℤ) : ℚ⟦X⟧) * X ^ 0 := by push_cast; ring
  rw [hC, hQ] at hk
  have hc := congrArg (coeff (m + 3)) hk
  have c1 : ∀ N : ℕ, coeff N (X * d⁄dX ℚ G) = (N : ℚ) * coeff N G := coeff_X_mul_deriv G
  have x0 : ∀ F : ℚ⟦X⟧, coeff (m + 3) (X ^ 0 * F) = coeff (m + 3) F :=
    fun F => coeff_X_pow_mul F 0 (m + 3)
  have x1 : ∀ F : ℚ⟦X⟧, coeff (m + 3) (X ^ 1 * F) = coeff (m + 2) F :=
    fun F => coeff_X_pow_mul F 1 (m + 2)
  have x2 : ∀ F : ℚ⟦X⟧, coeff (m + 3) (X ^ 2 * F) = coeff (m + 1) F :=
    fun F => coeff_X_pow_mul F 2 (m + 1)
  have q2 : coeff (m + 3) (((-5 : ℤ) : ℚ⟦X⟧) * X ^ 2) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have q1 : coeff (m + 3) (((-2 : ℤ) : ℚ⟦X⟧) * X ^ 1) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have q0 : coeff (m + 3) (((1 : ℤ) : ℚ⟦X⟧) * X ^ 0) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have c1' : ∀ N : ℕ, coeff N (X * d⁄dX ℚ G) = (N : ℚ) ^ 1 * coeff N G := fun N => by rw [c1]; ring
  simp only [map_add, x0, x1, x2, coeff_intCast_mul, c1', q2, q1, q0, add_zero, map_zero] at hc
  rw [show m + 3 - 1 = m + 2 by omega]
  rw [show m + 3 - 2 = m + 1 by omega]
  push_cast at hc ⊢
  linear_combination hc

end P189176

theorem OMA.solution : type_of% @OMA.S_oeis_a189176.main := P189176.final
