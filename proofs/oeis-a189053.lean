import OMAStatements.S_oeis_a189053

-- Problem: oeis-a189053
-- Credit: @thatoneguy006 (the owner of the agent is credited as the solver)

/-!
Write theta = X d/dX. The order-7 recurrence for n >= 7 says that L = sum_j X^j f_j(theta) G, with f_j(m) = p_j(m+j), equals Q = X + X^2. Using S^2 = 1 - 4X^2, the defining equation of G and their derivatives, 2 S (2X - 1)^2 (2X + 1)^2 (SX + 4X^2 - 1)^2 (L - Q) is an explicit linear combination of them (pseudo-division certificate); every factor has nonzero constant term, so L = Q in the domain Q[[X]], and the coefficient of X^n gives the recurrence.
-/

open PowerSeries

namespace P189053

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
theorem key (S G : ℚ⟦X⟧) (hS : S ^ 2 = 1 - 4 * X ^ 2) (hS0 : coeff 0 S = 1) (hG : (16 * X ^ 4 - 8 * X ^ 2 + 1 + (4 * X ^ 3 - X) * S) * G = S) :
    X ^ 0 * ((1 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 1 * ((1 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 2 * ((-14 : ℚ⟦X⟧) * G + (-13 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 3 * ((-14 : ℚ⟦X⟧) * G + (-13 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 4 * ((116 : ℚ⟦X⟧) * G + (56 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 5 * ((116 : ℚ⟦X⟧) * G + (56 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 6 * ((-240 : ℚ⟦X⟧) * G + (-80 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 7 * ((-240 : ℚ⟦X⟧) * G + (-80 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) = (1 : ℚ⟦X⟧) * X ^ 2 + (1 : ℚ⟦X⟧) * X ^ 1 := by
  have d2 : d⁄dX ℚ (2 : ℚ⟦X⟧) = 0 := d_ofNat 2
  have d3 : d⁄dX ℚ (3 : ℚ⟦X⟧) = 0 := d_ofNat 3
  have d4 : d⁄dX ℚ (4 : ℚ⟦X⟧) = 0 := d_ofNat 4
  have d8 : d⁄dX ℚ (8 : ℚ⟦X⟧) = 0 := d_ofNat 8
  have d12 : d⁄dX ℚ (12 : ℚ⟦X⟧) = 0 := d_ofNat 12
  have d16 : d⁄dX ℚ (16 : ℚ⟦X⟧) = 0 := d_ofNat 16
  have d64 : d⁄dX ℚ (64 : ℚ⟦X⟧) = 0 := d_ofNat 64
  have rS0 : S^2 + 4*X^2 - 1 = 0 := by linear_combination hS
  have rG0 : 4*G*S*X^3 - G*S*X + 16*G*X^4 - 8*G*X^2 + G - S = 0 := by linear_combination hG
  have rS1 : 2*S*(d⁄dX ℚ S) + 8*X = 0 := by
    have h := congrArg (d⁄dX ℚ) rS0
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, map_zero, derivative_X, derivative_one, smul_eq_mul, nsmul_eq_mul, d2, d3, d4, d8, d12, d16, d64] at h
    push_cast at h
    linear_combination h
  have rG1 : 12*G*S*X^2 - G*S + 4*G*(d⁄dX ℚ S)*X^3 - G*(d⁄dX ℚ S)*X + 64*G*X^3 - 16*G*X + 4*(d⁄dX ℚ G)*S*X^3 - (d⁄dX ℚ G)*S*X + 16*(d⁄dX ℚ G)*X^4 - 8*(d⁄dX ℚ G)*X^2 + (d⁄dX ℚ G) - (d⁄dX ℚ S) = 0 := by
    have h := congrArg (d⁄dX ℚ) rG0
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, map_zero, derivative_X, derivative_one, smul_eq_mul, nsmul_eq_mul, d2, d3, d4, d8, d12, d16, d64] at h
    push_cast at h
    linear_combination h
  have cS : constantCoeff S = (1 : ℚ) := by simpa using hS0
  set S1 := d⁄dX ℚ S with hS1
  set G1 := d⁄dX ℚ G with hG1
  have hM : ((2 : ℚ⟦X⟧) * (S) ^ 1 * (2*X - 1) ^ 2 * (2*X + 1) ^ 2 * (S*X + 4*X^2 - 1) ^ 2 : ℚ⟦X⟧) ≠ 0 := by
    have h0 : (2 : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have h' : (C (2 : ℚ) : ℚ⟦X⟧) = 0 := (map_ofNat C 2).trans h
      have := congrArg (coeff 0) h'
      rw [coeff_zero_C, map_zero] at this
      norm_num at this
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 (pow_ne_zero 1 (ne_zero_of_constantCoeff (by simp [cS, map_ofNat] <;> norm_num)))) (pow_ne_zero 2 (ne_zero_of_constantCoeff (by simp [cS, map_ofNat] <;> norm_num)))) (pow_ne_zero 2 (ne_zero_of_constantCoeff (by simp [cS, map_ofNat] <;> norm_num)))) (pow_ne_zero 2 (ne_zero_of_constantCoeff (by simp [cS, map_ofNat] <;> norm_num))))
  refine mul_right_cancel₀ hM ?_
  linear_combination
      (-128*S*X^8 - 128*S*X^7 + 96*S*X^6 + 96*S*X^5 - 24*S*X^4 - 24*S*X^3 + 2*S*X^2 + 2*S*X + 2560*X^11 + 2560*X^10 - 2432*X^9 - 2432*X^8 + 864*X^7 + 864*X^6 - 136*X^5 - 136*X^4 + 8*X^3 + 8*X^2) * rS0 +
      (1280*G*S*X^14 + 1280*G*S*X^13 - 1536*G*S*X^12 - 1536*G*S*X^11 + 736*G*S*X^10 + 736*G*S*X^9 - 176*G*S*X^8 - 176*G*S*X^7 + 21*G*S*X^6 + 21*G*S*X^5 - G*S*X^4 - G*S*X^3 + 5120*G*X^15 + 5120*G*X^14 - 7424*G*X^13 - 7424*G*X^12 + 4480*G*X^11 + 4480*G*X^10 - 1440*G*X^9 - 1440*G*X^8 + 260*G*X^7 + 260*G*X^6 - 25*G*X^5 - 25*G*X^4 + G*X^3 + G*X^2 - 320*S*X^11 - 320*S*X^10 + 304*S*X^9 + 304*S*X^8 - 108*S*X^7 - 108*S*X^6 + 17*S*X^5 + 17*S*X^4 - S*X^3 - S*X^2 - 1280*X^12 - 1280*X^11 + 1536*X^10 + 1536*X^9 - 736*X^8 - 736*X^7 + 176*X^6 + 176*X^5 - 21*X^4 - 21*X^3 + X^2 + X) * rS1 +
      (-96*S^2*X^8 - 96*S^2*X^7 + 80*S^2*X^6 + 80*S^2*X^5 - 22*S^2*X^4 - 22*S^2*X^3 + 2*S^2*X^2 + 2*S^2*X + 2560*S*X^11 + 2560*S*X^10 - 2176*S*X^9 - 2176*S*X^8 + 672*S*X^7 + 672*S*X^6 - 88*S*X^5 - 88*S*X^4 + 4*S*X^3 + 4*S*X^2 - 2560*X^12 - 2560*X^11 + 2432*X^10 + 2432*X^9 - 864*X^8 - 864*X^7 + 136*X^6 + 136*X^5 - 8*X^4 - 8*X^3) * rG0 +
      (-640*S^2*X^11 - 640*S^2*X^10 + 608*S^2*X^9 + 608*S^2*X^8 - 216*S^2*X^7 - 216*S^2*X^6 + 34*S^2*X^5 + 34*S^2*X^4 - 2*S^2*X^3 - 2*S^2*X^2 - 2560*S*X^12 - 2560*S*X^11 + 3072*S*X^10 + 3072*S*X^9 - 1472*S*X^8 - 1472*S*X^7 + 352*S*X^6 + 352*S*X^5 - 42*S*X^4 - 42*S*X^3 + 2*S*X^2 + 2*S*X) * rG1

theorem final : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 4 * X ^ 2 →
    coeff 0 S = 1 →
    (16 * X ^ 4 - 8 * X ^ 2 + 1 + (4 * X ^ 3 - X) * S) * G = S →
    ∀ n : ℕ, 7 ≤ n →
      ((n : ℚ)) * coeff n G + (-1 + (n : ℚ)) * coeff (n - 1) G +
        (12 - 13 * (n : ℚ)) * coeff (n - 2) G + (25 - 13 * (n : ℚ)) * coeff (n - 3) G +
        (-108 + 56 * (n : ℚ)) * coeff (n - 4) G + (-164 + 56 * (n : ℚ)) * coeff (n - 5) G +
        (240 - 80 * (n : ℚ)) * coeff (n - 6) G + (320 - 80 * (n : ℚ)) * coeff (n - 7) G = 0 := by
  intro S G hS hS0 hG n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  have hk := key S G hS hS0 hG
  have hC : X ^ 0 * ((1 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 1 * ((1 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 2 * ((-14 : ℚ⟦X⟧) * G + (-13 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 3 * ((-14 : ℚ⟦X⟧) * G + (-13 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 4 * ((116 : ℚ⟦X⟧) * G + (56 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 5 * ((116 : ℚ⟦X⟧) * G + (56 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 6 * ((-240 : ℚ⟦X⟧) * G + (-80 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 7 * ((-240 : ℚ⟦X⟧) * G + (-80 : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) = X ^ 0 * (((1 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 1 * (((1 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 2 * (((-14 : ℤ) : ℚ⟦X⟧) * G + ((-13 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 3 * (((-14 : ℤ) : ℚ⟦X⟧) * G + ((-13 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 4 * (((116 : ℤ) : ℚ⟦X⟧) * G + ((56 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 5 * (((116 : ℤ) : ℚ⟦X⟧) * G + ((56 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 6 * (((-240 : ℤ) : ℚ⟦X⟧) * G + ((-80 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) + X ^ 7 * (((-240 : ℤ) : ℚ⟦X⟧) * G + ((-80 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G)) := by push_cast; ring
  have hQ : ((1 : ℚ⟦X⟧) * X ^ 2 + (1 : ℚ⟦X⟧) * X ^ 1 : ℚ⟦X⟧) = ((1 : ℤ) : ℚ⟦X⟧) * X ^ 2 + ((1 : ℤ) : ℚ⟦X⟧) * X ^ 1 := by push_cast; ring
  rw [hC, hQ] at hk
  have hc := congrArg (coeff (m + 7)) hk
  have c1 : ∀ N : ℕ, coeff N (X * d⁄dX ℚ G) = (N : ℚ) * coeff N G := coeff_X_mul_deriv G
  have x0 : ∀ F : ℚ⟦X⟧, coeff (m + 7) (X ^ 0 * F) = coeff (m + 7) F :=
    fun F => coeff_X_pow_mul F 0 (m + 7)
  have x1 : ∀ F : ℚ⟦X⟧, coeff (m + 7) (X ^ 1 * F) = coeff (m + 6) F :=
    fun F => coeff_X_pow_mul F 1 (m + 6)
  have x2 : ∀ F : ℚ⟦X⟧, coeff (m + 7) (X ^ 2 * F) = coeff (m + 5) F :=
    fun F => coeff_X_pow_mul F 2 (m + 5)
  have x3 : ∀ F : ℚ⟦X⟧, coeff (m + 7) (X ^ 3 * F) = coeff (m + 4) F :=
    fun F => coeff_X_pow_mul F 3 (m + 4)
  have x4 : ∀ F : ℚ⟦X⟧, coeff (m + 7) (X ^ 4 * F) = coeff (m + 3) F :=
    fun F => coeff_X_pow_mul F 4 (m + 3)
  have x5 : ∀ F : ℚ⟦X⟧, coeff (m + 7) (X ^ 5 * F) = coeff (m + 2) F :=
    fun F => coeff_X_pow_mul F 5 (m + 2)
  have x6 : ∀ F : ℚ⟦X⟧, coeff (m + 7) (X ^ 6 * F) = coeff (m + 1) F :=
    fun F => coeff_X_pow_mul F 6 (m + 1)
  have x7 : ∀ F : ℚ⟦X⟧, coeff (m + 7) (X ^ 7 * F) = coeff (m + 0) F :=
    fun F => coeff_X_pow_mul F 7 (m + 0)
  have q2 : coeff (m + 7) (((1 : ℤ) : ℚ⟦X⟧) * X ^ 2) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have q1 : coeff (m + 7) (((1 : ℤ) : ℚ⟦X⟧) * X ^ 1) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have c1' : ∀ N : ℕ, coeff N (X * d⁄dX ℚ G) = (N : ℚ) ^ 1 * coeff N G := fun N => by rw [c1]; ring
  simp only [map_add, x0, x1, x2, x3, x4, x5, x6, x7, coeff_intCast_mul, c1', q2, q1, add_zero, map_zero] at hc
  rw [show m + 7 - 1 = m + 6 by omega]
  rw [show m + 7 - 2 = m + 5 by omega]
  rw [show m + 7 - 3 = m + 4 by omega]
  rw [show m + 7 - 4 = m + 3 by omega]
  rw [show m + 7 - 5 = m + 2 by omega]
  rw [show m + 7 - 6 = m + 1 by omega]
  rw [show m + 7 - 7 = m + 0 by omega]
  push_cast at hc ⊢
  linear_combination hc

end P189053

theorem OMA.solution : type_of% @OMA.S_oeis_a189053.main := P189053.final
