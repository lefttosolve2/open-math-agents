import OMAStatements.S_oeis_a144637
import Mathlib


/-!
Proof. Write u, v, w for the first three derivatives of B and s = B^2 + 2B + 2. Differentiating
B^3 + 3B^2 + 6B = 6x three times gives s u = 2, s v = -(2B + 2) u^2 and
s w = -6(B + 1) u v - 2 u^3, while A = B^2/2 gives D A = B u, D^2 A = u^2 + B v and
D^3 A = 3 u v + B w. An explicit polynomial certificate then shows that s^5 times
(54x^3 + 72x^2 + 30x) D^3 A + (153x^2 + 96x - 5) D^2 A + (12x - 21) D A + 10 A + 5
vanishes; s is a unit, so this differential equation holds. Its coefficient of x^(n-2), for
n >= 3, is the recurrence divided by (n-2)!.
-/

namespace OMA.P_oeis_a144637
open OMA.S_oeis_a144637 PowerSeries

theorem dn (k : ℕ) : derivative ℚ (k : ℚ⟦X⟧) = 0 := Derivation.map_natCast _ k
theorem d2 : derivative ℚ (2 : ℚ⟦X⟧) = 0 := by exact_mod_cast dn 2
theorem d3 : derivative ℚ (3 : ℚ⟦X⟧) = 0 := by exact_mod_cast dn 3
theorem d6 : derivative ℚ (6 : ℚ⟦X⟧) = 0 := by exact_mod_cast dn 6

theorem ode (B A : ℚ⟦X⟧) (hB0 : constantCoeff B = 0) (hG : B ^ 3 + 3 * B ^ 2 + 6 * B = 6 * X) (hA : 2 * A = B ^ 2) :
    (54 * X ^ 3 + 72 * X ^ 2 + 30 * X) * derivative ℚ (derivative ℚ (derivative ℚ A)) +
      (153 * X ^ 2 + 96 * X - 5) * derivative ℚ (derivative ℚ A) +
      (12 * X - 21) * derivative ℚ A + 10 * A + 5 = 0 := by
  set u := derivative ℚ B with hu
  set v := derivative ℚ u with hv
  set w := derivative ℚ v with hw
  have c3 : C (1 / 3 : ℚ) * 3 = 1 := by
    rw [show (3 : ℚ⟦X⟧) = C 3 from (map_ofNat C 3).symm, ← map_mul]; norm_num
  have c2 : C (1 / 2 : ℚ) * 2 = 1 := by
    rw [show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat C 2).symm, ← map_mul]; norm_num
  have h1 : (3 * B ^ 2 + 6 * B + 6) * u = 6 := by
    have := congrArg (derivative ℚ) hG
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, d3, d6,
      derivative_X, nsmul_eq_mul] at this
    push_cast at this
    linear_combination this
  have r1 : (B ^ 2 + 2 * B + 2) * u - 2 = 0 := by
    linear_combination C (1 / 3 : ℚ) * h1 - ((B ^ 2 + 2 * B + 2) * u - 2) * c3
  have r2 : (B ^ 2 + 2 * B + 2) * v - (-(2 * B + 2) * u ^ 2) = 0 := by
    have := congrArg (derivative ℚ) r1
    simp only [map_sub, map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, d2,
      nsmul_eq_mul, map_zero] at this
    push_cast at this
    linear_combination this
  have r3 : (B ^ 2 + 2 * B + 2) * w - (-6 * (B + 1) * u * v - 2 * u ^ 3) = 0 := by
    have := congrArg (derivative ℚ) r2
    simp only [map_sub, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
      smul_eq_mul, d2, nsmul_eq_mul, map_zero] at this
    push_cast at this
    linear_combination this
  have hA1 : derivative ℚ A = B * u := by
    have := congrArg (derivative ℚ) hA
    simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, d2, nsmul_eq_mul] at this
    push_cast at this
    linear_combination C (1 / 2 : ℚ) * this - (derivative ℚ A - B * u) * c2
  have hA2 : derivative ℚ (derivative ℚ A) = u ^ 2 + B * v := by
    rw [hA1]
    simp only [Derivation.leibniz, smul_eq_mul]
    ring
  have hA3 : derivative ℚ (derivative ℚ (derivative ℚ A)) = 3 * u * v + B * w := by
    rw [hA2]
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    push_cast; ring
  have hs : IsUnit (B ^ 2 + 2 * B + 2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp only [map_add, map_mul, map_pow, hB0, map_ofNat]
    norm_num
  have key : (B ^ 2 + 2 * B + 2) ^ 5 * ((54 * X ^ 3 + 72 * X ^ 2 + 30 * X) *
      derivative ℚ (derivative ℚ (derivative ℚ A)) +
      (153 * X ^ 2 + 96 * X - 5) * derivative ℚ (derivative ℚ A) +
      (12 * X - 21) * derivative ℚ A + 10 * A + 5) = 0 := by
    rw [hA3, hA2, hA1]
    linear_combination (54*B^9*X^3 + 72*B^9*X^2 + 30*B^9*X + 432*B^8*X^3 + 576*B^8*X^2 + 240*B^8*X + 1728*B^7*X^3 + 2304*B^7*X^2 + 960*B^7*X + 4320*B^6*X^3 + 5760*B^6*X^2 + 2400*B^6*X + 7344*B^5*X^3 + 9792*B^5*X^2 + 4080*B^5*X + 8640*B^4*X^3 + 11520*B^4*X^2 + 4800*B^4*X + 6912*B^3*X^3 + 9216*B^3*X^2 + 3840*B^3*X + 3456*B^2*X^3 + 4608*B^2*X^2 + 1920*B^2*X + 864*B*X^3 + 1152*B*X^2 + 480*B*X) * r3 + (153*B^9*X^2 + 96*B^9*X - 5*B^9 - 162*B^8*X^3*u - 216*B^8*X^2*u + 1224*B^8*X^2 - 90*B^8*X*u + 768*B^8*X - 40*B^8 - 972*B^7*X^3*u - 1296*B^7*X^2*u + 4896*B^7*X^2 - 540*B^7*X*u + 3072*B^7*X - 160*B^7 - 2592*B^6*X^3*u - 3456*B^6*X^2*u + 12240*B^6*X^2 - 1440*B^6*X*u + 7680*B^6*X - 400*B^6 - 3240*B^5*X^3*u - 4320*B^5*X^2*u + 20808*B^5*X^2 - 1800*B^5*X*u + 13056*B^5*X - 680*B^5 + 24480*B^4*X^2 + 15360*B^4*X - 800*B^4 + 6480*B^3*X^3*u + 8640*B^3*X^2*u + 19584*B^3*X^2 + 3600*B^3*X*u + 12288*B^3*X - 640*B^3 + 10368*B^2*X^3*u + 13824*B^2*X^2*u + 9792*B^2*X^2 + 5760*B^2*X*u + 6144*B^2*X - 320*B^2 + 7776*B*X^3*u + 10368*B*X^2*u + 2448*B*X^2 + 4320*B*X*u + 1536*B*X - 80*B + 2592*X^3*u + 3456*X^2*u + 1440*X*u) * r2 + (12*B^9*X - 21*B^9 - 153*B^8*X^2*u - 96*B^8*X*u + 96*B^8*X + 5*B^8*u - 168*B^8 + 216*B^7*X^3*u^2 + 288*B^7*X^2*u^2 - 918*B^7*X^2*u + 120*B^7*X*u^2 - 576*B^7*X*u + 384*B^7*X + 30*B^7*u - 672*B^7 + 972*B^6*X^3*u^2 + 1296*B^6*X^2*u^2 - 2448*B^6*X^2*u - 306*B^6*X^2 + 540*B^6*X*u^2 - 1536*B^6*X*u + 768*B^6*X + 80*B^6*u - 1670*B^6 + 1296*B^5*X^3*u^2 + 432*B^5*X^3*u + 1728*B^5*X^2*u^2 - 2484*B^5*X^2*u - 1224*B^5*X^2 + 720*B^5*X*u^2 - 1680*B^5*X*u + 864*B^5*X + 100*B^5*u - 2816*B^5 - 1512*B^4*X^3*u^2 + 1080*B^4*X^3*u - 2016*B^4*X^2*u^2 + 1440*B^4*X^2*u - 1836*B^4*X^2 - 840*B^4*X*u^2 + 600*B^4*X*u + 768*B^4*X - 3300*B^4 - 7776*B^3*X^3*u^2 - 432*B^3*X^3*u + 864*B^3*X^3 - 10368*B^3*X^2*u^2 + 5544*B^3*X^2*u + 1152*B^3*X^2 - 4320*B^3*X*u^2 + 3600*B^3*X*u + 2016*B^3*X - 200*B^3*u - 2688*B^3 - 11664*B^2*X^3*u^2 - 4320*B^2*X^3*u + 432*B^2*X^3 - 15552*B^2*X^2*u^2 + 4032*B^2*X^2*u + 4248*B^2*X^2 - 6480*B^2*X*u^2 + 3744*B^2*X*u + 3312*B^2*X - 320*B^2*u - 1464*B^2 - 8640*B*X^3*u^2 - 6048*B*X^3*u - 3456*B*X^3 - 11520*B*X^2*u^2 - 720*B*X^2*u + 288*B*X^2 - 4800*B*X*u^2 + 1248*B*X*u + 1344*B*X - 240*B*u - 496*B - 2592*X^3*u^2 - 2592*X^3*u - 2592*X^3 - 3456*X^2*u^2 - 1008*X^2*u - 1008*X^2 - 1440*X*u^2 + 96*X*u + 96*X - 80*u - 80) * r1 + (-(-5*B^9 - 35*B^8 - 120*B^7 - 54*B^6*X - 238*B^6 - 240*B^5*X - 280*B^5 - 444*B^4*X - 148*B^4 + 288*B^3*X^2 - 192*B^3*X + 64*B^3 + 144*B^2*X^2 - 168*B^2*X + 168*B^2 - 1152*B*X^2 - 768*B*X + 112*B - 864*X^2 - 336*X + 32)) * hG + 5 * (B ^ 2 + 2 * B + 2) ^ 5 * hA
  exact (hs.pow 5).mul_right_eq_zero.mp key

end OMA.P_oeis_a144637

namespace OMA.P_oeis_a144637
open OMA.S_oeis_a144637 PowerSeries

theorem coeffs (A : ℚ⟦X⟧)
    (E : (54 * X ^ 3 + 72 * X ^ 2 + 30 * X) * derivative ℚ (derivative ℚ (derivative ℚ A)) +
      (153 * X ^ 2 + 96 * X - 5) * derivative ℚ (derivative ℚ A) +
      (12 * X - 21) * derivative ℚ A + 10 * A + 5 = 0) (j : ℕ) :
    coeff j (C 54 * (X ^ 3 * derivative ℚ (derivative ℚ (derivative ℚ A))) +
      C 72 * (X ^ 2 * derivative ℚ (derivative ℚ (derivative ℚ A))) +
      C 30 * (X ^ 1 * derivative ℚ (derivative ℚ (derivative ℚ A))) +
      C 153 * (X ^ 2 * derivative ℚ (derivative ℚ A)) + C 96 * (X ^ 1 * derivative ℚ (derivative ℚ A)) +
      C (-5) * derivative ℚ (derivative ℚ A) + C 12 * (X ^ 1 * derivative ℚ A) +
      C (-21) * derivative ℚ A + C 10 * A + C 5) = 0 := by
  have E' : C 54 * (X ^ 3 * derivative ℚ (derivative ℚ (derivative ℚ A))) +
      C 72 * (X ^ 2 * derivative ℚ (derivative ℚ (derivative ℚ A))) +
      C 30 * (X ^ 1 * derivative ℚ (derivative ℚ (derivative ℚ A))) +
      C 153 * (X ^ 2 * derivative ℚ (derivative ℚ A)) + C 96 * (X ^ 1 * derivative ℚ (derivative ℚ A)) +
      C (-5) * derivative ℚ (derivative ℚ A) + C 12 * (X ^ 1 * derivative ℚ A) +
      C (-21) * derivative ℚ A + C 10 * A + C (5 : ℚ) = 0 := by
    simp only [map_ofNat, map_neg, pow_one]
    linear_combination E
  rw [E', map_zero]

end OMA.P_oeis_a144637

open OMA.P_oeis_a144637 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a144637.main := by
  intro B A hB0 hG hA n hn
  have E := ode B A hB0 hG hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h := coeffs A E (m + 1)
  simp only [map_add, coeff_C_mul, coeff_X_pow_mul', coeff_derivative, coeff_C] at h
  rcases m with _ | _ | m
  · simp at h
    simp only [show 0 + 3 - 1 = 2 by rfl, show 0 + 3 - 2 = 1 by rfl, Nat.factorial]
    push_cast at h ⊢
    linear_combination h
  · simp at h
    simp only [show 0 + 1 + 3 - 1 = 3 by rfl, show 0 + 1 + 3 - 2 = 2 by rfl, Nat.factorial]
    push_cast at h ⊢
    linear_combination 2 * h
  · simp at h
    rw [show m + 1 + 1 + 3 - 1 = m + 4 by omega, show m + 1 + 1 + 3 - 2 = m + 3 by omega,
      show m + 1 + 1 + 3 = m + 5 by omega, Nat.factorial_succ (m + 4), Nat.factorial_succ (m + 3)]
    push_cast at h ⊢
    linear_combination ((m + 3).factorial : ℚ) * h
