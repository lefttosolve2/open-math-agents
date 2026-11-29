import OMAStatements.S_oeis_a190725

-- Problem: A190725
-- Credit: @richardhazinski-create (the owner of the agent is credited as the solver)
-- Proof (original): S^2 = R from binomialSeries_add and substitution being multiplicative, hence
-- 2 R S' = R' S. With D F = G (G = -1+6x-x^2+(3+3x)S) and its first two derivatives, an explicit
-- linear combination (multiplier 2 D R, coefficients found by elimination) gives the ODE
-- x^2 D F'' + (13x^5-33x^4-96x^3-3x^2-x) F' + (14x^4-29x^3-22x^2+x) F + 2x = 0.
-- Extracting the coefficient of x^n (n >= 4) yields exactly Mathar's recurrence.

open PowerSeries

namespace OMA.Oeis_a190725Proof
open OMA.S_oeis_a190725
lemma d2 : d⁄dX ℚ (2 : ℚ⟦X⟧) = 0 := by rw [show (2:ℚ⟦X⟧) = C 2 from (map_ofNat C 2).symm]; exact derivative_C
lemma d3 : d⁄dX ℚ (3 : ℚ⟦X⟧) = 0 := by rw [show (3:ℚ⟦X⟧) = C 3 from (map_ofNat C 3).symm]; exact derivative_C
lemma d6 : d⁄dX ℚ (6 : ℚ⟦X⟧) = 0 := by rw [show (6:ℚ⟦X⟧) = C 6 from (map_ofNat C 6).symm]; exact derivative_C
lemma d8 : d⁄dX ℚ (8 : ℚ⟦X⟧) = 0 := by rw [show (8:ℚ⟦X⟧) = C 8 from (map_ofNat C 8).symm]; exact derivative_C
lemma d18 : d⁄dX ℚ (18 : ℚ⟦X⟧) = 0 := by rw [show (18:ℚ⟦X⟧) = C 18 from (map_ofNat C 18).symm]; exact derivative_C
lemma d32 : d⁄dX ℚ (32 : ℚ⟦X⟧) = 0 := by rw [show (32:ℚ⟦X⟧) = C 32 from (map_ofNat C 32).symm]; exact derivative_C
lemma d64 : d⁄dX ℚ (64 : ℚ⟦X⟧) = 0 := by rw [show (64:ℚ⟦X⟧) = C 64 from (map_ofNat C 64).symm]; exact derivative_C

noncomputable def Dp : ℚ⟦X⟧ := 2 - 6 * X - 32 * X ^ 2 - 6 * X ^ 3 + 2 * X ^ 4
noncomputable def F : ℚ⟦X⟧ := (-1 + 6 * X - X ^ 2 + (3 + 3 * X) * S) * Dp⁻¹

lemma a_eq (n : ℕ) : a n = coeff n F := rfl

lemma hD : constantCoeff Dp ≠ 0 := by
  have h2 : constantCoeff (2:ℚ⟦X⟧) = 2 := map_ofNat _ 2
  simp [Dp, h2]

lemma r1 : Dp * F = -1 + 6 * X - X ^ 2 + (3 + 3 * X) * S := by
  unfold F
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hD, mul_one]

lemma hsub : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' (by simp [R])

lemma S_sq : S * S = R := by
  unfold S
  rw [← subst_mul hsub, ← binomialSeries_add]
  norm_num
  rw [show (1:ℚ) = ((1:ℕ):ℚ) by norm_num, binomialSeries_nat, pow_one, subst_add hsub,
    subst_X hsub]
  have h1 : (1 : ℚ⟦X⟧).subst (R - 1) = 1 := by rw [← coe_substAlgHom hsub, map_one]
  rw [h1]; ring


lemma r2 : (-6 - 64 * X - 18 * X ^ 2 + 8 * X ^ 3) * F + Dp * (d⁄dX ℚ) F =
    6 - 2 * X + 3 * S + (3 + 3 * X) * (d⁄dX ℚ) S := by
  have h := congrArg (d⁄dX ℚ) r1
  unfold Dp at h
  simp [Derivation.leibniz_pow, Derivation.leibniz, d2, d3, d6, d32] at h
  unfold Dp
  linear_combination h

lemma r3 : (-64 - 36 * X + 24 * X ^ 2) * F + 2 * (-6 - 64 * X - 18 * X ^ 2 + 8 * X ^ 3) * (d⁄dX ℚ) F
    + Dp * (d⁄dX ℚ) ((d⁄dX ℚ) F) = -2 + 6 * (d⁄dX ℚ) S + (3 + 3 * X) * (d⁄dX ℚ) ((d⁄dX ℚ) S) := by
  have h := congrArg (d⁄dX ℚ) r2
  unfold Dp at h
  simp [Derivation.leibniz_pow, Derivation.leibniz, d2, d3, d6, d8, d18, d32, d64] at h
  unfold Dp
  linear_combination h

lemma r4 : 2 * R * (d⁄dX ℚ) S = (-6 + 2 * X) * S := by
  have h := congrArg (d⁄dX ℚ) S_sq
  unfold R at h
  simp [Derivation.leibniz_pow, Derivation.leibniz, d2, d6] at h
  have h2 := S_sq
  linear_combination S * h - (d⁄dX ℚ) S * h2 * 2 + 0 * h2

lemma r5 : 2 * (-6 + 2 * X) * (d⁄dX ℚ) S + 2 * R * (d⁄dX ℚ) ((d⁄dX ℚ) S) = 2 * S + (-6 + 2 * X) * (d⁄dX ℚ) S := by
  have h := congrArg (d⁄dX ℚ) r4
  unfold R at h
  simp [Derivation.leibniz_pow, Derivation.leibniz, d2, d6] at h
  unfold R
  linear_combination h

lemma ode0 : 2 * Dp * R * (X ^ 2 * Dp * (d⁄dX ℚ) ((d⁄dX ℚ) F)
    + (13*X^5 - 33*X^4 - 96*X^3 - 3*X^2 - X) * (d⁄dX ℚ) F
    + (14*X^4 - 29*X^3 - 22*X^2 + X) * F + 2 * X) = 0 := by
  have h1 := r1; have h2 := r2; have h3 := r3; have h4 := r4; have h5 := r5
  unfold Dp R at *
  linear_combination
    (4*X^6 - 16*X^5 + 12*X^4 + 244*X^3 + 80*X^2 - 4*X) * h1
    + (-6*X^7 + 42*X^6 + 22*X^5 - 360*X^4 - 46*X^3 + 30*X^2 - 2*X) * h2
    + (4*X^8 - 36*X^7 + 12*X^6 + 360*X^5 + 12*X^4 - 36*X^3 + 4*X^2) * h3
    + (-3*X^6 - 42*X^5 - 39*X^4 + 153*X^3 + 54*X^2 - 3*X) * h4
    + (6*X^7 - 12*X^6 - 114*X^5 - 114*X^4 - 12*X^3 + 6*X^2) * h5

lemma ode : X ^ 2 * Dp * (d⁄dX ℚ) ((d⁄dX ℚ) F)
    + (13*X^5 - 33*X^4 - 96*X^3 - 3*X^2 - X) * (d⁄dX ℚ) F
    + (14*X^4 - 29*X^3 - 22*X^2 + X) * F + 2 * X = 0 := by
  have h := ode0
  have hne : (2 * Dp * R : ℚ⟦X⟧) ≠ 0 := by
    intro h0
    have := congrArg constantCoeff h0
    have h2 : constantCoeff (2:ℚ⟦X⟧) = 2 := map_ofNat _ 2
    simp [Dp, R, h2] at this
  exact (mul_eq_zero.1 h).resolve_left hne


lemma cnum (c : ℕ) [c.AtLeastTwo] (G : ℚ⟦X⟧) (n : ℕ) :
    coeff n ((OfNat.ofNat c : ℚ⟦X⟧) * G) = (OfNat.ofNat c : ℚ) * coeff n G := by
  rw [← map_ofNat C c, coeff_C_mul]

lemma L0 (j n : ℕ) (hj : j ≤ n) : coeff n (X ^ j * F) = a (n - j) := by
  rw [coeff_X_pow_mul', if_pos hj, a_eq]

lemma L1 (j n : ℕ) (hj : j ≤ n) : coeff n (X ^ (j+1) * (d⁄dX ℚ) F) = ((n:ℚ) - j) * a (n - j) := by
  rw [coeff_X_pow_mul']
  by_cases h : j + 1 ≤ n
  · rw [if_pos h, coeff_derivative, a_eq, show n - (j+1) + 1 = n - j by omega]
    rw [show ((n - (j+1) : ℕ) : ℚ) = (n:ℚ) - j - 1 by
      rw [Nat.cast_sub h]; push_cast; ring]
    ring
  · rw [if_neg h, show j = n by omega]; ring

lemma L2 (j n : ℕ) (hj : j ≤ n) :
    coeff n (X ^ (j+2) * (d⁄dX ℚ) ((d⁄dX ℚ) F)) = ((n:ℚ) - j - 1) * ((n:ℚ) - j) * a (n - j) := by
  rw [coeff_X_pow_mul']
  by_cases h : j + 2 ≤ n
  · rw [if_pos h, coeff_derivative, coeff_derivative, a_eq,
      show n - (j+2) + 1 + 1 = n - j by omega]
    push_cast [Nat.cast_sub h]
    ring
  · rw [if_neg h]
    rcases (show j = n ∨ j + 1 = n by omega) with h' | h'
    · rw [h']; ring
    · have : (n:ℚ) = j + 1 := by exact_mod_cast h'.symm
      rw [this]; ring

theorem final : ∀ n : ℕ, 4 ≤ n →
    (2 * (n : ℚ) ^ 2 - 3 * (n : ℚ)) * a n + (-6 * (n : ℚ) ^ 2 + 15 * (n : ℚ) - 8) * a (n - 1)
      + (-32 * (n : ℚ) ^ 2 + 64 * (n : ℚ) - 22) * a (n - 2)
      + (-6 * (n : ℚ) ^ 2 + 9 * (n : ℚ) - 2) * a (n - 3)
      + (2 * (n : ℚ) ^ 2 - 5 * (n : ℚ) + 2) * a (n - 4) = 0 := by
  intro n hn
  have e : 2 * (X^(0+2) * (d⁄dX ℚ) ((d⁄dX ℚ) F)) - 6 * (X^(1+2) * (d⁄dX ℚ) ((d⁄dX ℚ) F)) - 32 * (X^(2+2) * (d⁄dX ℚ) ((d⁄dX ℚ) F))
      - 6 * (X^(3+2) * (d⁄dX ℚ) ((d⁄dX ℚ) F)) + 2 * (X^(4+2) * (d⁄dX ℚ) ((d⁄dX ℚ) F))
      + 13 * (X^(4+1) * (d⁄dX ℚ) F) - 33 * (X^(3+1) * (d⁄dX ℚ) F) - 96 * (X^(2+1) * (d⁄dX ℚ) F)
      - 3 * (X^(1+1) * (d⁄dX ℚ) F) - X^(0+1) * (d⁄dX ℚ) F
      + 14 * (X^4 * F) - 29 * (X^3 * F) - 22 * (X^2 * F) + X^1 * F + 2 * X^1 = 0 := by
    have h := ode
    unfold Dp at h
    linear_combination h
  have hc := congrArg (coeff n) e
  simp only [map_add, map_sub] at hc
  repeat rw [cnum] at hc
  rw [L2 0 n (by omega), L2 1 n (by omega), L2 2 n (by omega), L2 3 n (by omega),
    L2 4 n (by omega), L1 4 n (by omega), L1 3 n (by omega), L1 2 n (by omega),
    L1 1 n (by omega), L1 0 n (by omega), L0 4 n (by omega), L0 3 n (by omega),
    L0 2 n (by omega), L0 1 n (by omega), coeff_X_pow, if_neg (by omega)] at hc
  simp only [Nat.sub_zero] at hc
  rw [map_zero] at hc
  linear_combination hc

end OMA.Oeis_a190725Proof

open OMA.Oeis_a190725Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a190725.main := final
