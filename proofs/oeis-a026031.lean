import OMAStatements.S_oeis_a026031
import Mathlib

/-
A026031: the coefficients a(n) of A = (U + V S) / W, where S is the square root of
R = 1 - 4 * X with S(0) = 1, U = 1 - 10 * X + 36 * X ^ 2 - 56 * X ^ 3 + 34 * X ^ 4 - 4 * X ^ 5, V = -1 + 8 * X - 22 * X ^ 2 + 24 * X ^ 3 - 8 * X ^ 4, W = 2,
satisfy the stated recurrence with polynomial coefficients.

- sqrt_sq: S^2 = R, because the binomial series with exponent 1/2 squares to 1 + X and
  substitution is a ring homomorphism.
- ode: differentiating S^2 = R and multiplying by S gives 2 R S' = R' S.
- odeA: with A W = U + V S this yields the first-order equation
  2 R V W A' + (2 R V W' - (2 R V' + V R') W) A = 2 R V U' - (2 R V' + V R') U.
- For the given polynomials this equation is written out, and comparing the coefficient of
  X^m on both sides gives the recurrence, up to a rational factor.
-/

namespace OMA.P026031

open PowerSeries

lemma sqrt_sq (R : PowerSeries ℚ) (hR : constantCoeff R = 1) :
    ((PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)) ^ 2 = R := by
  have ha : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' (by simp [hR])
  have h1 : PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) ^ 2 = 1 + X := by
    have h := binomialSeries_add (A := ℚ) (1 / 2 : ℚ) (1 / 2 : ℚ)
    have h2 := binomialSeries_nat (R := ℚ) (A := ℚ) 1
    rw [pow_two, ← h, show (1 / 2 : ℚ) + 1 / 2 = ((1 : ℕ) : ℚ) by norm_num, h2, pow_one]
  rw [← subst_pow ha, h1, subst_add ha, subst_X ha, ← coe_substAlgHom ha, map_one]
  ring

lemma ode (R S : PowerSeries ℚ) (hS : S ^ 2 = R) :
    2 * R * d⁄dX ℚ S = d⁄dX ℚ R * S := by
  have h := congrArg (d⁄dX ℚ) hS
  rw [derivative_pow] at h
  have h' : 2 * S * d⁄dX ℚ S = d⁄dX ℚ R := by simpa using h
  calc 2 * R * d⁄dX ℚ S = S * (2 * S * d⁄dX ℚ S) := by
        rw [← hS]
        ring
    _ = S * d⁄dX ℚ R := by rw [h']
    _ = d⁄dX ℚ R * S := mul_comm _ _

lemma odeA (R S U V W A : PowerSeries ℚ) (hS : S ^ 2 = R) (hA : A * W = U + V * S) :
    2 * R * V * W * d⁄dX ℚ A +
        (2 * R * V * d⁄dX ℚ W - (2 * R * d⁄dX ℚ V + V * d⁄dX ℚ R) * W) * A =
      2 * R * V * d⁄dX ℚ U - (2 * R * d⁄dX ℚ V + V * d⁄dX ℚ R) * U := by
  have h1 := ode R S hS
  have h2 := congrArg (d⁄dX ℚ) hA
  rw [Derivation.leibniz, map_add, Derivation.leibniz] at h2
  simp only [smul_eq_mul] at h2
  linear_combination (2 * R * V) * h2 + V ^ 2 * h1 - (2 * R * d⁄dX ℚ V + V * d⁄dX ℚ R) * hA

lemma d_ofNat (n : ℕ) [n.AtLeastTwo] :
    d⁄dX ℚ (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat (C (R := ℚ)) n, derivative_C]


end OMA.P026031

open OMA.P026031 OMA.S_oeis_a026031 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a026031.main := by
  let U : ℚ⟦X⟧ := 1 - 10*X + 36*X^2 - 56*X^3 + 34*X^4 - 4*X^5
  let V : ℚ⟦X⟧ := -1 + 8*X - 22*X^2 + 24*X^3 - 8*X^4
  let A := (U + V*S) * (2 : ℚ⟦X⟧)⁻¹
  have ha (n) : a n = coeff (n + 6) A := rfl
  have hs : S^2 = R := sqrt_sq R (by simp [R, map_ofNat])
  have hA : A * 2 = U + V*S := by
    dsimp only [A]
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [map_ofNat]), mul_one]
  have h := odeA R S U V 2 A hs hA
  simp [R, U, V, Derivation.leibniz, d_ofNat] at h
  have hg : (-1 + 2 * X : ℚ⟦X⟧) ≠ 0 := by
    intro e
    have := congrArg constantCoeff e
    simp [map_ofNat] at this
  have eq : C (4 : ℚ) * (d⁄dX ℚ A * X^0) + C (-40 : ℚ) * (d⁄dX ℚ A * X^1) +
      C (136 : ℚ) * (d⁄dX ℚ A * X^2) + C (-176 : ℚ) * (d⁄dX ℚ A * X^3) +
      C (64 : ℚ) * (d⁄dX ℚ A * X^4) + C (40 : ℚ) * (A * X^0) +
      C (-288 : ℚ) * (A * X^1) + C (592 : ℚ) * (A * X^2) + C (-288 : ℚ) * (A * X^3) =
      C (32 : ℚ) * X^7 + C (-64 : ℚ) * X^8 := by
    apply mul_left_cancel₀ hg
    simp only [map_neg, map_ofNat]
    linear_combination h
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  have hc := congrArg (coeff (k + 11)) eq
  simp (disch := omega) only [map_add, coeff_C_mul, coeff_mul_X_pow',
    if_pos, coeff_C_of_ne_zero, coeff_derivative] at hc
  simp only [ha]
  simp (disch := omega) only [Nat.add_sub_assoc, Nat.reduceSub, Nat.cast_add, Nat.cast_ofNat,
    Nat.add_assoc, Nat.reduceAdd] at hc ⊢
  linear_combination (1 / 4 : ℚ) * hc
