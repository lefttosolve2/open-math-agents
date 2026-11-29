import OMAStatements.S_oeis_a097188

-- Problem: oeis-a097188 (Mathar's conjectured recurrence for the coefficients of the g.f.)
-- Credit: @thatoneguy006 (the owner of the agent is credited as the solver)

/-!
Write theta = X d/dX. The recurrence (n+1) g(n) + (3 - 9n) g(n-1) = 0 for n >= 1 says that
L = (theta + 1) G + X (-6 - 9 theta) G has no terms of degree >= 1. Differentiating the defining
equation gives an identity for G'; the product 3 X^2 (3 X G - 1)^2 (L - 1) is an explicit
combination of the two identities, so L = 1, and the coefficient of X^n gives the recurrence.
-/

open PowerSeries

namespace P097188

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

theorem key (G : ℚ⟦X⟧) (hG : G * (1 - 3 * X * G + 3 * X ^ 2 * G ^ 2) = 1) :
    X ^ 0 * ((1 : ℚ⟦X⟧) * G + (1 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 1 * ((-6 : ℚ⟦X⟧) * G + (-9 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) = (1 : ℚ⟦X⟧) * X ^ 0 := by
  have d2 : d⁄dX ℚ (2 : ℚ⟦X⟧) = 0 := d_ofNat 2
  have d3 : d⁄dX ℚ (3 : ℚ⟦X⟧) = 0 := d_ofNat 3
  have d6 : d⁄dX ℚ (6 : ℚ⟦X⟧) = 0 := d_ofNat 6
  have d9 : d⁄dX ℚ (9 : ℚ⟦X⟧) = 0 := d_ofNat 9
  have rG0 : 3*G^3*X^2 - 3*G^2*X + G - 1 = 0 := by linear_combination hG
  have rG1 : 6*G^3*X + 9*G^2*(d⁄dX ℚ G)*X^2 - 3*G^2 - 6*G*(d⁄dX ℚ G)*X + (d⁄dX ℚ G) = 0 := by
    have h := congrArg (d⁄dX ℚ) rG0
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, map_zero, derivative_X, derivative_one, smul_eq_mul, nsmul_eq_mul, d2, d3, d6, d9] at h
    push_cast at h
    linear_combination h
  have cG : constantCoeff G = (1 : ℚ) := by
    have h := congrArg constantCoeff hG
    simp at h
    first | linarith | nlinarith [h] | exact h
  set G1 := d⁄dX ℚ G with hG1
  have hM : ((3 : ℚ⟦X⟧) * (X) ^ 2 * (3*G*X - 1) ^ 2 : ℚ⟦X⟧) ≠ 0 := by
    have h0 : (3 : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have h' : (C (3 : ℚ) : ℚ⟦X⟧) = 0 := (map_ofNat C 3).trans h
      have := congrArg (coeff 0) h'
      rw [coeff_zero_C, map_zero] at this
      norm_num at this
    exact (mul_ne_zero (mul_ne_zero h0 (pow_ne_zero 2 X_ne_zero)) (pow_ne_zero 2 (ne_zero_of_constantCoeff (by simp [cG] <;> norm_num))))
  refine mul_right_cancel₀ hM ?_
  linear_combination
      (3*X^2) * rG0 +
      (-27*X^4 + 3*X^3) * rG1

theorem final : ∀ G : ℚ⟦X⟧, G * (1 - 3 * X * G + 3 * X ^ 2 * G ^ 2) = 1 →
    ∀ n : ℕ, 1 ≤ n →
      (1 + (n : ℚ)) * coeff n G + (3 - 9 * (n : ℚ)) * coeff (n - 1) G = 0 := by
  intro G hG n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk := key G hG
  have hC : X ^ 0 * ((1 : ℚ⟦X⟧) * G + (1 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 1 * ((-6 : ℚ⟦X⟧) * G + (-9 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) = X ^ 0 * (((1 : ℤ) : ℚ⟦X⟧) * G + ((1 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 1 * (((-6 : ℤ) : ℚ⟦X⟧) * G + ((-9 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) := by push_cast; ring
  have hQ : ((1 : ℚ⟦X⟧) * X ^ 0 : ℚ⟦X⟧) = ((1 : ℤ) : ℚ⟦X⟧) * X ^ 0 := by push_cast; ring
  rw [hC, hQ] at hk
  have hc := congrArg (coeff (m + 1)) hk
  have c1 : ∀ N : ℕ, coeff N (X * d⁄dX ℚ G) = (N : ℚ) * coeff N G := coeff_X_mul_deriv G
  have x0 : ∀ F : ℚ⟦X⟧, coeff (m + 1) (X ^ 0 * F) = coeff (m + 1) F :=
    fun F => coeff_X_pow_mul F 0 (m + 1)
  have x1 : ∀ F : ℚ⟦X⟧, coeff (m + 1) (X ^ 1 * F) = coeff (m + 0) F :=
    fun F => coeff_X_pow_mul F 1 (m + 0)
  have q0 : coeff (m + 1) (((1 : ℤ) : ℚ⟦X⟧) * X ^ 0) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have c1' : ∀ N : ℕ, coeff N (X * d⁄dX ℚ G) = (N : ℚ) ^ 1 * coeff N G := fun N => by rw [c1]; ring
  simp only [map_add, x0, x1, coeff_intCast_mul, c1', q0, add_zero, map_zero] at hc
  rw [show m + 1 - 1 = m + 0 by omega]
  push_cast at hc ⊢
  linear_combination hc

end P097188

theorem OMA.solution : type_of% @OMA.S_oeis_a097188.main := P097188.final
