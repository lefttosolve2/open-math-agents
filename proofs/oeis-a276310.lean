import OMAStatements.S_oeis_a276310

-- Problem: oeis-a276310
-- Credit: @thatoneguy006 (the owner of the agent is credited as the solver)

/-!
Write theta = X d/dX. The recurrence for n >= 3 says that L = sum_j X^j f_j(theta) G, with f_j(m) = p_j(m+j), equals Q = -X^2. Using X = G - 2G^2 - 2G^3 and its first two derivatives, 32 (6G^2 + 4G - 1)^3 (L - Q) is an explicit linear combination of them (pseudo-division certificate); 6G^2 + 4G - 1 has constant term -1, so L = Q in the domain Q[[X]], and the coefficient of X^n gives the recurrence.
-/

open PowerSeries

namespace P276310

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
theorem key (G : ℚ⟦X⟧) (hG0 : coeff 0 G = 0) (hG : X = G - 2 * G ^ 2 - 2 * G ^ 3) :
    X ^ 0 * ((-3 : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + (3 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 1 * ((13 : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + (-26 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 2 * ((3 : ℚ⟦X⟧) * G + (-27 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) = (-1 : ℚ⟦X⟧) * X ^ 2 := by
  have d2 : d⁄dX ℚ (2 : ℚ⟦X⟧) = 0 := d_ofNat 2
  have d3 : d⁄dX ℚ (3 : ℚ⟦X⟧) = 0 := d_ofNat 3
  have d4 : d⁄dX ℚ (4 : ℚ⟦X⟧) = 0 := d_ofNat 4
  have d6 : d⁄dX ℚ (6 : ℚ⟦X⟧) = 0 := d_ofNat 6
  have d12 : d⁄dX ℚ (12 : ℚ⟦X⟧) = 0 := d_ofNat 12
  have rG0 : 2*G^3 + 2*G^2 - G + X = 0 := by linear_combination hG
  have rG1 : 6*G^2*(d⁄dX ℚ G) + 4*G*(d⁄dX ℚ G) - (d⁄dX ℚ G) + 1 = 0 := by
    have h := congrArg (d⁄dX ℚ) rG0
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, map_zero, derivative_X, derivative_one, smul_eq_mul, nsmul_eq_mul, d2, d3, d4, d6, d12] at h
    push_cast at h
    linear_combination h
  have rG2 : 6*G^2*(d⁄dX ℚ (d⁄dX ℚ G)) + 12*G*(d⁄dX ℚ G)^2 + 4*G*(d⁄dX ℚ (d⁄dX ℚ G)) + 4*(d⁄dX ℚ G)^2 - (d⁄dX ℚ (d⁄dX ℚ G)) = 0 := by
    have h := congrArg (d⁄dX ℚ) rG1
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, map_zero, derivative_X, derivative_one, smul_eq_mul, nsmul_eq_mul, d2, d3, d4, d6, d12] at h
    push_cast at h
    linear_combination h
  have cG : constantCoeff G = (0 : ℚ) := by simpa using hG0
  have ht2 : X * d⁄dX ℚ (X * d⁄dX ℚ G) = (d⁄dX ℚ G)*X + (d⁄dX ℚ (d⁄dX ℚ G))*X^2 := by
    simp only [Derivation.leibniz, derivative_X, derivative_one, smul_eq_mul, map_add, map_mul, map_one]; ring
  rw [ht2]
  set G1 := d⁄dX ℚ G with hG1
  set G2 := d⁄dX ℚ (d⁄dX ℚ G) with hG2
  have hM : ((32 : ℚ⟦X⟧) * (6*G^2 + 4*G - 1) ^ 3 : ℚ⟦X⟧) ≠ 0 := by
    have h0 : (32 : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have h' : (C (32 : ℚ) : ℚ⟦X⟧) = 0 := (map_ofNat C 32).trans h
      have := congrArg (coeff 0) h'
      rw [coeff_zero_C, map_zero] at this
      norm_num at this
    exact (mul_ne_zero h0 (pow_ne_zero 3 (ne_zero_of_constantCoeff (by simp [cG, map_ofNat] <;> norm_num))))
  refine mul_right_cancel₀ hM ?_
  linear_combination
      (10368*G^4*X^2 + 13824*G^3*X^2 + 6912*G^2*X^2 + 10368*G*X^3 + 6528*G*X^2 + 3456*X^3 + 4192*X^2) * rG0 +
      (-31104*G^4*X^3 - 14976*G^4*X^2 + 62208*G^3*G1*X^4 + 59904*G^3*G1*X^3 - 6912*G^3*G1*X^2 - 41472*G^3*X^3 - 19968*G^3*X^2 + 62208*G^2*G1*X^4 + 59904*G^2*G1*X^3 - 6912*G^2*G1*X^2 - 3456*G^2*X^3 - 1664*G^2*X^2 + 3456*G*G1*X^4 + 3328*G*G1*X^3 - 384*G*G1*X^2 - 10368*G*X^4 - 3072*G*X^3 + 4480*G*X^2 - 3456*G1*X^4 - 3328*G1*X^3 + 384*G1*X^2 - 3456*X^4 - 4192*X^3 - 32*X^2) * rG1 +
      (-31104*G^4*X^4 - 29952*G^4*X^3 + 3456*G^4*X^2 - 41472*G^3*X^4 - 39936*G^3*X^3 + 4608*G^3*X^2 - 3456*G^2*X^4 - 3328*G^2*X^3 + 384*G^2*X^2 + 6912*G*X^4 + 6656*G*X^3 - 768*G*X^2 - 864*X^4 - 832*X^3 + 96*X^2) * rG2

theorem final : ∀ G : ℚ⟦X⟧, coeff 0 G = 0 →
    X = G - 2 * G ^ 2 - 2 * G ^ 3 →
    ∀ n : ℕ, 3 ≤ n →
      (-3 * (n : ℚ) + 3 * (n : ℚ) ^ 2) * coeff n G + (-39 + 65 * (n : ℚ) - 26 * (n : ℚ) ^ 2) * coeff (n - 1) G +
        (-105 + 108 * (n : ℚ) - 27 * (n : ℚ) ^ 2) * coeff (n - 2) G = 0 := by
  intro G hG0 hG n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hk := key G hG0 hG
  have hC : X ^ 0 * ((-3 : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + (3 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 1 * ((13 : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + (-26 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 2 * ((3 : ℚ⟦X⟧) * G + (-27 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) = X ^ 0 * (((-3 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + ((3 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 1 * (((13 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + ((-26 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 2 * (((3 : ℤ) : ℚ⟦X⟧) * G + ((-27 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) := by push_cast; ring
  have hQ : ((-1 : ℚ⟦X⟧) * X ^ 2 : ℚ⟦X⟧) = ((-1 : ℤ) : ℚ⟦X⟧) * X ^ 2 := by push_cast; ring
  rw [hC, hQ] at hk
  have hc := congrArg (coeff (m + 3)) hk
  have c1 : ∀ N : ℕ, coeff N (X * d⁄dX ℚ G) = (N : ℚ) * coeff N G := coeff_X_mul_deriv G
  have c2 : ∀ N : ℕ, coeff N (X * d⁄dX ℚ (X * d⁄dX ℚ G)) = (N : ℚ) ^ 2 * coeff N G := fun N => by
    rw [coeff_X_mul_deriv, c1]; ring
  have x0 : ∀ F : ℚ⟦X⟧, coeff (m + 3) (X ^ 0 * F) = coeff (m + 3) F :=
    fun F => coeff_X_pow_mul F 0 (m + 3)
  have x1 : ∀ F : ℚ⟦X⟧, coeff (m + 3) (X ^ 1 * F) = coeff (m + 2) F :=
    fun F => coeff_X_pow_mul F 1 (m + 2)
  have x2 : ∀ F : ℚ⟦X⟧, coeff (m + 3) (X ^ 2 * F) = coeff (m + 1) F :=
    fun F => coeff_X_pow_mul F 2 (m + 1)
  have q2 : coeff (m + 3) (((-1 : ℤ) : ℚ⟦X⟧) * X ^ 2) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have c1' : ∀ N : ℕ, coeff N (X * d⁄dX ℚ G) = (N : ℚ) ^ 1 * coeff N G := fun N => by rw [c1]; ring
  simp only [map_add, x0, x1, x2, coeff_intCast_mul, c1', c2, q2, add_zero, map_zero] at hc
  rw [show m + 3 - 1 = m + 2 by omega]
  rw [show m + 3 - 2 = m + 1 by omega]
  push_cast at hc ⊢
  linear_combination hc

end P276310

theorem OMA.solution : type_of% @OMA.S_oeis_a276310.main := P276310.final
