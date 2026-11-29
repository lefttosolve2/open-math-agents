import OMAStatements.S_oeis_a134424

-- Problem: oeis-a134424
-- Credit: @thatoneguy006 (the owner of the agent is credited as the solver)

/-!
Write theta = X d/dX. The order-10 recurrence with quadratic coefficients for n >= 10 says that L = sum_j X^j f_j(theta) G, with f_j(m) = p_j(m+j), equals the polynomial Q = -12X^2 + 288X^3 + 288X^5 + 12X^6. Using the defining equations of T and G and their first two derivatives, X^8 (X^2 - X - 1)^3 (X^2 + 3X - 1)^3 (2TX^2 + X^2 + X - 1)^3 (L - Q) is an explicit linear combination of them (pseudo-division certificate), so L = Q in the domain Q[[X]], and the coefficient of X^n gives the recurrence.
-/

open PowerSeries

namespace P134424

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

theorem key (T G : ℚ⟦X⟧) (hT : T = 1 + X * T + X ^ 2 * T + X ^ 2 * T ^ 2) (hG : G * ((1 + X - X ^ 2) * (1 - 3 * X - X ^ 2)) = X ^ 2 * (1 + X ^ 2) * T ^ 2) :
    X ^ 0 * ((14 : ℚ⟦X⟧) * G + (-3 : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + (-5 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 1 * ((244 : ℚ⟦X⟧) * G + (112 : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + (-5 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 2 * ((-812 : ℚ⟦X⟧) * G + (-115 : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + (135 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 3 * ((-1776 : ℚ⟦X⟧) * G + (-490 : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + (10 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 4 * ((2430 : ℚ⟦X⟧) * G + (-859 : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + (-725 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 5 * ((2352 : ℚ⟦X⟧) * G + (-470 : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + (-235 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 6 * ((-1248 : ℚ⟦X⟧) * G + (2041 : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + (725 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 7 * ((-756 : ℚ⟦X⟧) * G + (530 : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + (10 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 8 * ((42 : ℚ⟦X⟧) * G + (-655 : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + (-135 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 9 * ((-132 : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + (-5 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 10 * ((17 : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + (5 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) = (12 : ℚ⟦X⟧) * X ^ 6 + (288 : ℚ⟦X⟧) * X ^ 5 + (288 : ℚ⟦X⟧) * X ^ 3 + (-12 : ℚ⟦X⟧) * X ^ 2 := by
  have d2 : d⁄dX ℚ (2 : ℚ⟦X⟧) = 0 := d_ofNat 2
  have d3 : d⁄dX ℚ (3 : ℚ⟦X⟧) = 0 := d_ofNat 3
  have d4 : d⁄dX ℚ (4 : ℚ⟦X⟧) = 0 := d_ofNat 4
  have d5 : d⁄dX ℚ (5 : ℚ⟦X⟧) = 0 := d_ofNat 5
  have d6 : d⁄dX ℚ (6 : ℚ⟦X⟧) = 0 := d_ofNat 6
  have d8 : d⁄dX ℚ (8 : ℚ⟦X⟧) = 0 := d_ofNat 8
  have d10 : d⁄dX ℚ (10 : ℚ⟦X⟧) = 0 := d_ofNat 10
  have d12 : d⁄dX ℚ (12 : ℚ⟦X⟧) = 0 := d_ofNat 12
  have d16 : d⁄dX ℚ (16 : ℚ⟦X⟧) = 0 := d_ofNat 16
  have d20 : d⁄dX ℚ (20 : ℚ⟦X⟧) = 0 := d_ofNat 20
  have rT0 : -T^2*X^2 - T*X^2 - T*X + T - 1 = 0 := by linear_combination hT
  have rG0 : G*X^4 + 2*G*X^3 - 5*G*X^2 - 2*G*X + G - T^2*X^4 - T^2*X^2 = 0 := by linear_combination hG
  have rT1 : -2*T^2*X - 2*T*(d⁄dX ℚ T)*X^2 - 2*T*X - T - (d⁄dX ℚ T)*X^2 - (d⁄dX ℚ T)*X + (d⁄dX ℚ T) = 0 := by
    have h := congrArg (d⁄dX ℚ) rT0
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, map_zero, derivative_X, derivative_one, smul_eq_mul, nsmul_eq_mul, d2, d3, d4, d5, d6, d8, d10, d12, d16, d20] at h
    push_cast at h
    linear_combination h
  have rG1 : 4*G*X^3 + 6*G*X^2 - 10*G*X - 2*G + (d⁄dX ℚ G)*X^4 + 2*(d⁄dX ℚ G)*X^3 - 5*(d⁄dX ℚ G)*X^2 - 2*(d⁄dX ℚ G)*X + (d⁄dX ℚ G) - 4*T^2*X^3 - 2*T^2*X - 2*T*(d⁄dX ℚ T)*X^4 - 2*T*(d⁄dX ℚ T)*X^2 = 0 := by
    have h := congrArg (d⁄dX ℚ) rG0
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, map_zero, derivative_X, derivative_one, smul_eq_mul, nsmul_eq_mul, d2, d3, d4, d5, d6, d8, d10, d12, d16, d20] at h
    push_cast at h
    linear_combination h
  have rT2 : -2*T^2 - 8*T*(d⁄dX ℚ T)*X - 2*T*(d⁄dX ℚ (d⁄dX ℚ T))*X^2 - 2*T - 2*(d⁄dX ℚ T)^2*X^2 - 4*(d⁄dX ℚ T)*X - 2*(d⁄dX ℚ T) - (d⁄dX ℚ (d⁄dX ℚ T))*X^2 - (d⁄dX ℚ (d⁄dX ℚ T))*X + (d⁄dX ℚ (d⁄dX ℚ T)) = 0 := by
    have h := congrArg (d⁄dX ℚ) rT1
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, map_zero, derivative_X, derivative_one, smul_eq_mul, nsmul_eq_mul, d2, d3, d4, d5, d6, d8, d10, d12, d16, d20] at h
    push_cast at h
    linear_combination h
  have rG2 : 12*G*X^2 + 12*G*X - 10*G + 8*(d⁄dX ℚ G)*X^3 + 12*(d⁄dX ℚ G)*X^2 - 20*(d⁄dX ℚ G)*X - 4*(d⁄dX ℚ G) + (d⁄dX ℚ (d⁄dX ℚ G))*X^4 + 2*(d⁄dX ℚ (d⁄dX ℚ G))*X^3 - 5*(d⁄dX ℚ (d⁄dX ℚ G))*X^2 - 2*(d⁄dX ℚ (d⁄dX ℚ G))*X + (d⁄dX ℚ (d⁄dX ℚ G)) - 12*T^2*X^2 - 2*T^2 - 16*T*(d⁄dX ℚ T)*X^3 - 8*T*(d⁄dX ℚ T)*X - 2*T*(d⁄dX ℚ (d⁄dX ℚ T))*X^4 - 2*T*(d⁄dX ℚ (d⁄dX ℚ T))*X^2 - 2*(d⁄dX ℚ T)^2*X^4 - 2*(d⁄dX ℚ T)^2*X^2 = 0 := by
    have h := congrArg (d⁄dX ℚ) rG1
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, map_zero, derivative_X, derivative_one, smul_eq_mul, nsmul_eq_mul, d2, d3, d4, d5, d6, d8, d10, d12, d16, d20] at h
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
  have ht2 : X * d⁄dX ℚ (X * d⁄dX ℚ G) = (d⁄dX ℚ G)*X + (d⁄dX ℚ (d⁄dX ℚ G))*X^2 := by
    simp only [Derivation.leibniz, derivative_X, derivative_one, smul_eq_mul, map_add, map_mul, map_one]; ring
  rw [ht2]
  set T1 := d⁄dX ℚ T with hT1
  set T2 := d⁄dX ℚ (d⁄dX ℚ T) with hT2
  set G1 := d⁄dX ℚ G with hG1
  set G2 := d⁄dX ℚ (d⁄dX ℚ G) with hG2
  have hM : ((1 : ℚ⟦X⟧) * (X) ^ 8 * (X^2 - X - 1) ^ 3 * (X^2 + 3*X - 1) ^ 3 * (2*T*X^2 + X^2 + X - 1) ^ 3 : ℚ⟦X⟧) ≠ 0 := by
    have h0 : (1 : ℚ⟦X⟧) ≠ 0 := one_ne_zero
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 (pow_ne_zero 8 X_ne_zero)) (pow_ne_zero 3 (ne_zero_of_constantCoeff (by simp [cT, cG] <;> norm_num)))) (pow_ne_zero 3 (ne_zero_of_constantCoeff (by simp [cT, cG] <;> norm_num)))) (pow_ne_zero 3 (ne_zero_of_constantCoeff (by simp [cT, cG] <;> norm_num))))
  refine mul_right_cancel₀ hM ?_
  linear_combination
      (112*T^3*X^34 - 1376*T^3*X^33 - 14464*T^3*X^32 - 11392*T^3*X^31 + 123632*T^3*X^30 + 141184*T^3*X^29 - 393856*T^3*X^28 - 354976*T^3*X^27 + 407152*T^3*X^26 + 281856*T^3*X^25 + 281856*T^3*X^23 - 407152*T^3*X^22 - 354976*T^3*X^21 + 393856*T^3*X^20 + 141184*T^3*X^19 - 123632*T^3*X^18 - 11392*T^3*X^17 + 14464*T^3*X^16 - 1376*T^3*X^15 - 112*T^3*X^14 + 72*T^2*X^34 - 1344*T^2*X^33 - 14664*T^2*X^32 - 19872*T^2*X^31 + 127944*T^2*X^30 + 261408*T^2*X^29 - 437160*T^2*X^28 - 946080*T^2*X^27 + 688296*T^2*X^26 + 1238208*T^2*X^25 - 361896*T^2*X^24 - 361896*T^2*X^22 - 1238208*T^2*X^21 + 688296*T^2*X^20 + 946080*T^2*X^19 - 437160*T^2*X^18 - 261408*T^2*X^17 + 127944*T^2*X^16 + 19872*T^2*X^15 - 14664*T^2*X^14 + 1344*T^2*X^13 + 72*T^2*X^12 - 12*T*X^34 - 408*T*X^33 - 3084*T*X^32 - 3816*T*X^31 + 34104*T*X^30 + 88680*T*X^29 - 133596*T*X^28 - 487752*T*X^27 + 230136*T*X^26 + 1087560*T*X^25 - 166476*T*X^24 - 723144*T*X^23 - 723144*T*X^21 + 166476*T*X^20 + 1087560*T*X^19 - 230136*T*X^18 - 487752*T*X^17 + 133596*T*X^16 + 88680*T*X^15 - 34104*T*X^14 - 3816*T*X^13 + 3084*T*X^12 - 408*T*X^11 + 12*T*X^10 + 12*X^32 + 396*X^31 + 2772*X^30 + 3744*X^29 - 20676*X^28 - 53892*X^27 + 46788*X^26 + 194112*X^25 - 23796*X^24 - 251604*X^23 - 12876*X^22 - 12876*X^20 + 251604*X^19 - 23796*X^18 - 194112*X^17 + 46788*X^16 + 53892*X^15 - 20676*X^14 - 3744*X^13 + 2772*X^12 - 396*X^11 + 12*X^10) * rT0 +
      (-16*T^3*X^35 + 712*T^3*X^34 + 6624*T^3*X^33 + 6680*T^3*X^32 - 68336*T^3*X^31 - 120304*T^3*X^30 + 291664*T^3*X^29 + 537376*T^3*X^28 - 642064*T^3*X^27 - 996792*T^3*X^26 + 684592*T^3*X^25 + 846952*T^3*X^24 - 385344*T^3*X^23 - 280576*T^3*X^22 + 176784*T^3*X^21 + 36304*T^3*X^20 - 42656*T^3*X^19 + 3000*T^3*X^18 + 3744*T^3*X^17 - 952*T^3*X^16 + 64*T^3*X^15 + 4*T^2*X^35 + 736*T^2*X^34 + 6632*T^2*X^33 + 11072*T^2*X^32 - 61600*T^2*X^31 - 188000*T^2*X^30 + 209236*T^2*X^29 + 976864*T^2*X^28 - 354132*T^2*X^27 - 2395552*T^2*X^26 + 484944*T^2*X^25 + 2678176*T^2*X^24 - 324624*T^2*X^23 - 1400512*T^2*X^22 + 181932*T^2*X^21 + 293344*T^2*X^20 - 124396*T^2*X^19 - 8960*T^2*X^18 + 33280*T^2*X^17 - 8128*T^2*X^16 - 2552*T^2*X^15 + 1216*T^2*X^14 - 124*T^2*X^13 - 20*T*T1*X^36 - 80*T*T1*X^35 + 680*T*T1*X^34 + 3200*T*T1*X^33 - 4720*T*T1*X^32 - 29840*T*T1*X^31 + 14140*T*T1*X^30 + 113920*T*T1*X^29 - 28700*T*T1*X^28 - 165840*T*T1*X^27 + 26720*T*T1*X^26 + 26720*T*T1*X^24 + 165840*T*T1*X^23 - 28700*T*T1*X^22 - 113920*T*T1*X^21 + 14140*T*T1*X^20 + 29840*T*T1*X^19 - 4720*T*T1*X^18 - 3200*T*T1*X^17 + 680*T*T1*X^16 + 80*T*T1*X^15 - 20*T*T1*X^14 + 16*T*X^35 + 240*T*X^34 + 1336*T*X^33 + 2112*T*X^32 - 10800*T*X^31 - 47968*T*X^30 + 8544*T*X^29 + 298920*T*X^28 + 135704*T*X^27 - 956832*T*X^26 - 414744*T*X^25 + 1603648*T*X^24 + 413712*T*X^23 - 1218528*T*X^22 - 193904*T*X^21 + 339912*T*X^20 - 6456*T*X^19 + 16880*T*X^18 + 30504*T*X^17 - 27552*T*X^16 - 6400*T*X^15 + 5808*T*X^14 + 96*T*X^13 - 440*T*X^12 + 56*T*X^11 - 10*T1*X^36 - 50*T1*X^35 + 310*T1*X^34 + 1980*T1*X^33 - 1100*T1*X^32 - 18880*T1*X^31 - 5490*T1*X^30 + 78950*T1*X^29 + 35540*T1*X^28 - 154230*T1*X^27 - 55210*T1*X^26 + 96280*T1*X^25 + 96280*T1*X^23 + 55210*T1*X^22 - 154230*T1*X^21 - 35540*T1*X^20 + 78950*T1*X^19 + 5490*T1*X^18 - 18880*T1*X^17 + 1100*T1*X^16 + 1980*T1*X^15 - 310*T1*X^14 - 50*T1*X^13 + 10*T1*X^12) * rT1 +
      (-40*T^3*X^36 - 120*T^3*X^35 + 1440*T^3*X^34 + 4840*T^3*X^33 - 12840*T^3*X^32 - 42000*T^3*X^31 + 57440*T^3*X^30 + 128400*T^3*X^29 - 128360*T^3*X^28 - 74920*T^3*X^27 - 74920*T^3*X^25 + 128360*T^3*X^24 + 128400*T^3*X^23 - 57440*T^3*X^22 - 42000*T^3*X^21 + 12840*T^3*X^20 + 4840*T^3*X^19 - 1440*T^3*X^18 - 120*T^3*X^17 + 40*T^3*X^16 - 40*T^2*X^36 - 160*T^2*X^35 + 1360*T^2*X^34 + 6400*T^2*X^33 - 9440*T^2*X^32 - 59680*T^2*X^31 + 28280*T^2*X^30 + 227840*T^2*X^29 - 57400*T^2*X^28 - 331680*T^2*X^27 + 53440*T^2*X^26 + 53440*T^2*X^24 + 331680*T^2*X^23 - 57400*T^2*X^22 - 227840*T^2*X^21 + 28280*T^2*X^20 + 59680*T^2*X^19 - 9440*T^2*X^18 - 6400*T^2*X^17 + 1360*T^2*X^16 + 160*T^2*X^15 - 40*T^2*X^14 - 10*T*X^36 - 50*T*X^35 + 310*T*X^34 + 1980*T*X^33 - 1100*T*X^32 - 18880*T*X^31 - 5490*T*X^30 + 78950*T*X^29 + 35540*T*X^28 - 154230*T*X^27 - 55210*T*X^26 + 96280*T*X^25 + 96280*T*X^23 + 55210*T*X^22 - 154230*T*X^21 - 35540*T*X^20 + 78950*T*X^19 + 5490*T*X^18 - 18880*T*X^17 + 1100*T*X^16 + 1980*T*X^15 - 310*T*X^14 - 50*T*X^13 + 10*T*X^12) * rT2 +
      (96*T^3*X^32 + 3520*T^3*X^31 + 18448*T^3*X^30 - 10912*T^3*X^29 - 193952*T^3*X^28 - 60416*T^3*X^27 + 763808*T^3*X^26 + 274208*T^3*X^25 - 1286848*T^3*X^24 - 556064*T^3*X^23 + 1170960*T^3*X^22 + 415392*T^3*X^21 - 587808*T^3*X^20 - 130272*T^3*X^19 + 142080*T^3*X^18 + 7872*T^3*X^17 - 14368*T^3*X^16 + 1376*T^3*X^15 + 112*T^3*X^14 + 144*T^2*X^32 + 5424*T^2*X^31 + 32808*T^2*X^30 + 6024*T^2*X^29 - 334968*T^2*X^28 - 365184*T^2*X^27 + 1346016*T^2*X^26 + 1647648*T^2*X^25 - 2664672*T^2*X^24 - 3175680*T^2*X^23 + 2852616*T^2*X^22 + 3213624*T^2*X^21 - 2015064*T^2*X^20 - 1700208*T^2*X^19 + 899424*T^2*X^18 + 420336*T^2*X^17 - 222864*T^2*X^16 - 31296*T^2*X^15 + 23784*T^2*X^14 - 1896*T^2*X^13 - 168*T^2*X^12 + 72*T*X^32 + 2784*T*X^31 + 19044*T*X^30 + 16704*T*X^29 - 180876*T*X^28 - 353088*T*X^27 + 657900*T*X^26 + 1679424*T*X^25 - 1181520*T*X^24 - 3744000*T*X^23 + 1170804*T*X^22 + 4620960*T*X^21 - 827028*T*X^20 - 3464448*T*X^19 + 607140*T*X^18 + 1509984*T*X^17 - 350976*T*X^16 - 337248*T*X^15 + 107676*T*X^14 + 26592*T*X^13 - 12924*T*X^12 + 864*T*X^11 + 84*T*X^10 + 12*X^32 + 476*X^31 + 3626*X^30 + 5494*X^29 - 30536*X^28 - 91778*X^27 + 80948*X^26 + 448402*X^25 - 26666*X^24 - 1100824*X^23 - 231946*X^22 + 1589294*X^21 + 437188*X^20 - 1485406*X^19 - 338380*X^18 + 930262*X^17 + 91978*X^16 - 366368*X^15 + 20234*X^14 + 78586*X^13 - 15668*X^12 - 6442*X^11 + 2312*X^10 - 130*X^9 - 14*X^8) * rG0 +
      (-144*T^3*X^33 - 1192*T^3*X^32 - 560*T^3*X^31 + 14352*T^3*X^30 + 11616*T^3*X^29 - 81888*T^3*X^28 - 16240*T^3*X^27 + 245952*T^3*X^26 - 142176*T^3*X^25 - 250280*T^3*X^24 + 258064*T^3*X^23 + 104768*T^3*X^22 - 159760*T^3*X^21 - 12032*T^3*X^20 + 40256*T^3*X^19 - 4432*T^3*X^18 - 3520*T^3*X^17 + 952*T^3*X^16 - 64*T^3*X^15 - 216*T^2*X^33 - 2004*T^2*X^32 - 2412*T^2*X^31 + 22476*T^2*X^30 + 39792*T^2*X^29 - 126936*T^2*X^28 - 164616*T^2*X^27 + 467400*T^2*X^26 + 180024*T^2*X^25 - 957612*T^2*X^24 + 224940*T^2*X^23 + 919668*T^2*X^22 - 469584*T^2*X^21 - 414840*T^2*X^20 + 281976*T^2*X^19 + 71784*T^2*X^18 - 72312*T^2*X^17 + 2796*T^2*X^16 + 6612*T^2*X^15 - 1524*T^2*X^14 + 96*T^2*X^13 - 108*T*X^33 - 1110*T*X^32 - 2100*T*X^31 + 11034*T*X^30 + 32340*T*X^29 - 54810*T*X^28 - 165672*T*X^27 + 214860*T*X^26 + 406020*T*X^25 - 622494*T*X^24 - 456348*T*X^23 + 1051110*T*X^22 + 112572*T*X^21 - 902046*T*X^20 + 168360*T*X^19 + 384300*T*X^18 - 141252*T*X^17 - 70650*T*X^16 + 40860*T*X^15 + 1146*T*X^14 - 4020*T*X^13 + 810*T*X^12 - 48*T*X^11 - 18*X^33 - 203*X^32 - 517*X^31 + 1674*X^30 + 7579*X^29 - 5584*X^28 - 42137*X^27 + 17333*X^26 + 131092*X^25 - 71889*X^24 - 247477*X^23 + 202876*X^22 + 270005*X^21 - 306764*X^20 - 141043*X^19 + 242451*X^18 + 12448*X^17 - 99367*X^16 + 18577*X^15 + 18776*X^14 - 7289*X^13 - 726*X^12 + 797*X^11 - 143*X^10 + 8*X^9) * rG1 +
      (40*T^3*X^34 + 120*T^3*X^33 - 1480*T^3*X^32 - 4960*T^3*X^31 + 14320*T^3*X^30 + 46960*T^3*X^29 - 71760*T^3*X^28 - 175360*T^3*X^27 + 200120*T^3*X^26 + 250280*T^3*X^25 - 200120*T^3*X^24 - 175360*T^3*X^23 + 71760*T^3*X^22 + 46960*T^3*X^21 - 14320*T^3*X^20 - 4960*T^3*X^19 + 1480*T^3*X^18 + 120*T^3*X^17 - 40*T^3*X^16 + 60*T^2*X^34 + 240*T^2*X^33 - 2100*T^2*X^32 - 9840*T^2*X^31 + 16260*T^2*X^30 + 99360*T^2*X^29 - 58680*T^2*X^28 - 441120*T^2*X^27 + 144780*T^2*X^26 + 938640*T^2*X^25 - 224940*T^2*X^24 - 938640*T^2*X^23 + 144780*T^2*X^22 + 441120*T^2*X^21 - 58680*T^2*X^20 - 99360*T^2*X^19 + 16260*T^2*X^18 + 9840*T^2*X^17 - 2100*T^2*X^16 - 240*T^2*X^15 + 60*T^2*X^14 + 30*T*X^34 + 150*T*X^33 - 960*T*X^32 - 6090*T*X^31 + 4260*T*X^30 + 62730*T*X^29 + 12210*T*X^28 - 299580*T*X^27 - 118830*T*X^26 + 762270*T*X^25 + 284460*T*X^24 - 1051110*T*X^23 - 284460*T*X^22 + 762270*T*X^21 + 118830*T*X^20 - 299580*T*X^19 - 12210*T*X^18 + 62730*T*X^17 - 4260*T*X^16 - 6090*T*X^15 + 960*T*X^14 + 150*T*X^13 - 30*T*X^12 + 5*X^34 + 30*X^33 - 140*X^32 - 1200*X^31 - 145*X^30 + 12180*X^29 + 11780*X^28 - 58350*X^27 - 71770*X^26 + 157170*X^25 + 194260*X^24 - 254820*X^23 - 270005*X^22 + 254820*X^21 + 194260*X^20 - 157170*X^19 - 71770*X^18 + 58350*X^17 + 11780*X^16 - 12180*X^15 - 145*X^14 + 1200*X^13 - 140*X^12 - 30*X^11 + 5*X^10) * rG2

theorem final : ∀ T G : ℚ⟦X⟧, T = 1 + X * T + X ^ 2 * T + X ^ 2 * T ^ 2 →
    G * ((1 + X - X ^ 2) * (1 - 3 * X - X ^ 2)) = X ^ 2 * (1 + X ^ 2) * T ^ 2 →
    ∀ n : ℕ, 10 ≤ n →
      (14 - 3 * (n : ℚ) - 5 * (n : ℚ) ^ 2) * coeff n G + (127 + 122 * (n : ℚ) - 5 * (n : ℚ) ^ 2) * coeff (n - 1) G +
        (-42 - 655 * (n : ℚ) + 135 * (n : ℚ) ^ 2) * coeff (n - 2) G + (-216 - 550 * (n : ℚ) + 10 * (n : ℚ) ^ 2) * coeff (n - 3) G +
        (-5734 + 4941 * (n : ℚ) - 725 * (n : ℚ) ^ 2) * coeff (n - 4) G + (-1173 + 1880 * (n : ℚ) - 235 * (n : ℚ) ^ 2) * coeff (n - 5) G +
        (12606 - 6659 * (n : ℚ) + 725 * (n : ℚ) ^ 2) * coeff (n - 6) G + (-3976 + 390 * (n : ℚ) + 10 * (n : ℚ) ^ 2) * coeff (n - 7) G +
        (-3358 + 1505 * (n : ℚ) - 135 * (n : ℚ) ^ 2) * coeff (n - 8) G + (783 - 42 * (n : ℚ) - 5 * (n : ℚ) ^ 2) * coeff (n - 9) G +
        (330 - 83 * (n : ℚ) + 5 * (n : ℚ) ^ 2) * coeff (n - 10) G = 0 := by
  intro T G hT hG n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
  have hk := key T G hT hG
  have hC : X ^ 0 * ((14 : ℚ⟦X⟧) * G + (-3 : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + (-5 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 1 * ((244 : ℚ⟦X⟧) * G + (112 : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + (-5 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 2 * ((-812 : ℚ⟦X⟧) * G + (-115 : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + (135 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 3 * ((-1776 : ℚ⟦X⟧) * G + (-490 : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + (10 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 4 * ((2430 : ℚ⟦X⟧) * G + (-859 : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + (-725 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 5 * ((2352 : ℚ⟦X⟧) * G + (-470 : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + (-235 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 6 * ((-1248 : ℚ⟦X⟧) * G + (2041 : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + (725 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 7 * ((-756 : ℚ⟦X⟧) * G + (530 : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + (10 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 8 * ((42 : ℚ⟦X⟧) * G + (-655 : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + (-135 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 9 * ((-132 : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + (-5 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 10 * ((17 : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + (5 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) = X ^ 0 * (((14 : ℤ) : ℚ⟦X⟧) * G + ((-3 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + ((-5 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 1 * (((244 : ℤ) : ℚ⟦X⟧) * G + ((112 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + ((-5 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 2 * (((-812 : ℤ) : ℚ⟦X⟧) * G + ((-115 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + ((135 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 3 * (((-1776 : ℤ) : ℚ⟦X⟧) * G + ((-490 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + ((10 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 4 * (((2430 : ℤ) : ℚ⟦X⟧) * G + ((-859 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + ((-725 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 5 * (((2352 : ℤ) : ℚ⟦X⟧) * G + ((-470 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + ((-235 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 6 * (((-1248 : ℤ) : ℚ⟦X⟧) * G + ((2041 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + ((725 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 7 * (((-756 : ℤ) : ℚ⟦X⟧) * G + ((530 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + ((10 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 8 * (((42 : ℤ) : ℚ⟦X⟧) * G + ((-655 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + ((-135 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 9 * (((-132 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + ((-5 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + X ^ 10 * (((17 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ G) + ((5 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ G))) := by push_cast; ring
  have hQ : ((12 : ℚ⟦X⟧) * X ^ 6 + (288 : ℚ⟦X⟧) * X ^ 5 + (288 : ℚ⟦X⟧) * X ^ 3 + (-12 : ℚ⟦X⟧) * X ^ 2 : ℚ⟦X⟧) = ((12 : ℤ) : ℚ⟦X⟧) * X ^ 6 + ((288 : ℤ) : ℚ⟦X⟧) * X ^ 5 + ((288 : ℤ) : ℚ⟦X⟧) * X ^ 3 + ((-12 : ℤ) : ℚ⟦X⟧) * X ^ 2 := by push_cast; ring
  rw [hC, hQ] at hk
  have hc := congrArg (coeff (m + 10)) hk
  have c1 : ∀ N : ℕ, coeff N (X * d⁄dX ℚ G) = (N : ℚ) * coeff N G := coeff_X_mul_deriv G
  have c2 : ∀ N : ℕ, coeff N (X * d⁄dX ℚ (X * d⁄dX ℚ G)) = (N : ℚ) ^ 2 * coeff N G := fun N => by
    rw [coeff_X_mul_deriv, c1]; ring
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
  have q6 : coeff (m + 10) (((12 : ℤ) : ℚ⟦X⟧) * X ^ 6) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have q5 : coeff (m + 10) (((288 : ℤ) : ℚ⟦X⟧) * X ^ 5) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have q3 : coeff (m + 10) (((288 : ℤ) : ℚ⟦X⟧) * X ^ 3) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have q2 : coeff (m + 10) (((-12 : ℤ) : ℚ⟦X⟧) * X ^ 2) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have c1' : ∀ N : ℕ, coeff N (X * d⁄dX ℚ G) = (N : ℚ) ^ 1 * coeff N G := fun N => by rw [c1]; ring
  simp only [map_add, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, coeff_intCast_mul, c1', c2, q6, q5, q3, q2, add_zero, map_zero] at hc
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

end P134424

theorem OMA.solution : type_of% @OMA.S_oeis_a134424.main := P134424.final
