import OMAStatements.S_oeis_a144637

-- Problem: oeis-a144637
-- Credit: @thatoneguy006 (the owner of the agent is credited as the solver)

/-!
Writing alpha(n) = [x^n] A, the claim n! form divided by (n-2)! is the ordinary recurrence 5(6n-13) n (n-1) alpha(n) + 3(24n^2-88n+73)(n-1) alpha(n-1) + (3n-7)(3n-8)(6n-7) alpha(n-2) = 0 for n >= 3. With theta = X d/dX it says L = sum_j X^j f_j(theta) A, f_j(m) = p_j(m+j), equals Q = -5X^2. Using B^3 + 3B^2 + 6B = 6X, 2A = B^2 and their first four derivatives, 3888 (B^2 + 2B + 2)^5 (L - Q) is an explicit linear combination of them (pseudo-division certificate), so L = Q in the domain Q[[X]]; the coefficient of X^n, multiplied back by (n-2)!, gives Bala's recurrence.
-/

open PowerSeries

namespace P144637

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
theorem key (B A : ℚ⟦X⟧) (hB0 : constantCoeff B = 0) (hB : B ^ 3 + 3 * B ^ 2 + 6 * B = 6 * X) (hA : 2 * A = B ^ 2) :
    X ^ 0 * ((65 : ℚ⟦X⟧) * (X * d⁄dX ℚ A) + (-95 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ A)) + (30 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ A)))) + X ^ 1 * ((27 : ℚ⟦X⟧) * (X * d⁄dX ℚ A) + (-120 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ A)) + (72 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ A)))) + X ^ 2 * ((10 : ℚ⟦X⟧) * A + (-33 : ℚ⟦X⟧) * (X * d⁄dX ℚ A) + (-9 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ A)) + (54 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ A)))) = (-5 : ℚ⟦X⟧) * X ^ 2 := by
  have d2 : d⁄dX ℚ (2 : ℚ⟦X⟧) = 0 := d_ofNat 2
  have d3 : d⁄dX ℚ (3 : ℚ⟦X⟧) = 0 := d_ofNat 3
  have d6 : d⁄dX ℚ (6 : ℚ⟦X⟧) = 0 := d_ofNat 6
  have d18 : d⁄dX ℚ (18 : ℚ⟦X⟧) = 0 := d_ofNat 18
  have rB0 : B^3 + 3*B^2 + 6*B - 6*X = 0 := by linear_combination hB
  have rA0 : 2*A - B^2 = 0 := by linear_combination hA
  have rB1 : 3*B^2*(d⁄dX ℚ B) + 6*B*(d⁄dX ℚ B) + 6*(d⁄dX ℚ B) - 6 = 0 := by
    have h := congrArg (d⁄dX ℚ) rB0
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, map_zero, derivative_X, derivative_one, smul_eq_mul, nsmul_eq_mul, d2, d3, d6, d18] at h
    push_cast at h
    linear_combination h
  have rA1 : 2*(d⁄dX ℚ A) - 2*B*(d⁄dX ℚ B) = 0 := by
    have h := congrArg (d⁄dX ℚ) rA0
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, map_zero, derivative_X, derivative_one, smul_eq_mul, nsmul_eq_mul, d2, d3, d6, d18] at h
    push_cast at h
    linear_combination h
  have rB2 : 3*B^2*(d⁄dX ℚ (d⁄dX ℚ B)) + 6*B*(d⁄dX ℚ B)^2 + 6*B*(d⁄dX ℚ (d⁄dX ℚ B)) + 6*(d⁄dX ℚ B)^2 + 6*(d⁄dX ℚ (d⁄dX ℚ B)) = 0 := by
    have h := congrArg (d⁄dX ℚ) rB1
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, map_zero, derivative_X, derivative_one, smul_eq_mul, nsmul_eq_mul, d2, d3, d6, d18] at h
    push_cast at h
    linear_combination h
  have rA2 : 2*(d⁄dX ℚ (d⁄dX ℚ A)) - 2*B*(d⁄dX ℚ (d⁄dX ℚ B)) - 2*(d⁄dX ℚ B)^2 = 0 := by
    have h := congrArg (d⁄dX ℚ) rA1
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, map_zero, derivative_X, derivative_one, smul_eq_mul, nsmul_eq_mul, d2, d3, d6, d18] at h
    push_cast at h
    linear_combination h
  have rB3 : 3*B^2*(d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ B))) + 18*B*(d⁄dX ℚ B)*(d⁄dX ℚ (d⁄dX ℚ B)) + 6*B*(d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ B))) + 6*(d⁄dX ℚ B)^3 + 18*(d⁄dX ℚ B)*(d⁄dX ℚ (d⁄dX ℚ B)) + 6*(d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ B))) = 0 := by
    have h := congrArg (d⁄dX ℚ) rB2
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, map_zero, derivative_X, derivative_one, smul_eq_mul, nsmul_eq_mul, d2, d3, d6, d18] at h
    push_cast at h
    linear_combination h
  have rA3 : 2*(d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ A))) - 2*B*(d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ B))) - 6*(d⁄dX ℚ B)*(d⁄dX ℚ (d⁄dX ℚ B)) = 0 := by
    have h := congrArg (d⁄dX ℚ) rA2
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, map_zero, derivative_X, derivative_one, smul_eq_mul, nsmul_eq_mul, d2, d3, d6, d18] at h
    push_cast at h
    linear_combination h
  have cB : constantCoeff B = (0 : ℚ) := hB0
  have cA : constantCoeff A = (0 : ℚ) := by
    have h := congrArg constantCoeff hA
    rw [map_mul, map_pow, hB0, map_ofNat] at h
    linarith
  have ht2 : X * d⁄dX ℚ (X * d⁄dX ℚ A) = (d⁄dX ℚ A)*X + (d⁄dX ℚ (d⁄dX ℚ A))*X^2 := by
    simp only [Derivation.leibniz, derivative_X, derivative_one, smul_eq_mul, map_add, map_mul, map_one]; ring
  have ht3 : X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ A)) = (d⁄dX ℚ A)*X + 3*(d⁄dX ℚ (d⁄dX ℚ A))*X^2 + (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ A)))*X^3 := by
    simp only [Derivation.leibniz, derivative_X, derivative_one, smul_eq_mul, map_add, map_mul, map_one]; ring
  rw [ht3, ht2]
  set B1 := d⁄dX ℚ B with hB1
  set B2 := d⁄dX ℚ (d⁄dX ℚ B) with hB2
  set B3 := d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ B)) with hB3
  set A1 := d⁄dX ℚ A with hA1
  set A2 := d⁄dX ℚ (d⁄dX ℚ A) with hA2
  set A3 := d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ A)) with hA3
  have hM : ((3888 : ℚ⟦X⟧) * (B^2 + 2*B + 2) ^ 5 : ℚ⟦X⟧) ≠ 0 := by
    have h0 : (3888 : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have h' : (C (3888 : ℚ) : ℚ⟦X⟧) = 0 := (map_ofNat C 3888).trans h
      have := congrArg (coeff 0) h'
      rw [coeff_zero_C, map_zero] at this
      norm_num at this
    exact (mul_ne_zero h0 (pow_ne_zero 5 (ne_zero_of_constantCoeff (by simp [cB, cA, map_ofNat] <;> norm_num))))
  refine mul_right_cancel₀ hM ?_
  linear_combination
      (19440*B^9*X^2 + 136080*B^8*X^2 + 466560*B^7*X^2 + 209952*B^6*X^3 + 925344*B^6*X^2 + 933120*B^5*X^3 + 1088640*B^5*X^2 + 1726272*B^4*X^3 + 575424*B^4*X^2 - 1119744*B^3*X^4 + 746496*B^3*X^3 - 248832*B^3*X^2 - 559872*B^2*X^4 + 653184*B^2*X^3 - 653184*B^2*X^2 + 4478976*B*X^4 + 2985984*B*X^3 - 435456*B*X^2 + 3359232*X^4 + 1306368*X^3 - 124416*X^2) * rB0 +
      (15552*B^9*X^3 - 27216*B^9*X^2 - 198288*B^8*B1*X^4 - 124416*B^8*B1*X^3 + 6480*B^8*B1*X^2 + 124416*B^8*X^3 - 217728*B^8*X^2 + 279936*B^7*B1^2*X^5 + 373248*B^7*B1^2*X^4 + 155520*B^7*B1^2*X^3 - 1189728*B^7*B1*X^4 - 746496*B^7*B1*X^3 + 38880*B^7*B1*X^2 + 497664*B^7*X^3 - 870912*B^7*X^2 + 1259712*B^6*B1^2*X^5 + 1679616*B^6*B1^2*X^4 + 699840*B^6*B1^2*X^3 - 3172608*B^6*B1*X^4 - 1990656*B^6*B1*X^3 + 103680*B^6*B1*X^2 - 396576*B^6*X^4 + 995328*B^6*X^3 - 2164320*B^6*X^2 + 1679616*B^5*B1^2*X^5 + 2239488*B^5*B1^2*X^4 + 933120*B^5*B1^2*X^3 + 559872*B^5*B1*X^5 - 3219264*B^5*B1*X^4 - 2177280*B^5*B1*X^3 + 129600*B^5*B1*X^2 - 1586304*B^5*X^4 + 1119744*B^5*X^3 - 3649536*B^5*X^2 - 1959552*B^4*B1^2*X^5 - 2612736*B^4*B1^2*X^4 - 1088640*B^4*B1^2*X^3 + 1399680*B^4*B1*X^5 + 1866240*B^4*B1*X^4 + 777600*B^4*B1*X^3 - 2379456*B^4*X^4 + 995328*B^4*X^3 - 4276800*B^4*X^2 - 10077696*B^3*B1^2*X^5 - 13436928*B^3*B1^2*X^4 - 5598720*B^3*B1^2*X^3 - 559872*B^3*B1*X^5 + 7185024*B^3*B1*X^4 + 4665600*B^3*B1*X^3 - 259200*B^3*B1*X^2 + 1119744*B^3*X^5 + 1492992*B^3*X^4 + 2612736*B^3*X^3 - 3483648*B^3*X^2 - 15116544*B^2*B1^2*X^5 - 20155392*B^2*B1^2*X^4 - 8398080*B^2*B1^2*X^3 - 5598720*B^2*B1*X^5 + 5225472*B^2*B1*X^4 + 4852224*B^2*B1*X^3 - 414720*B^2*B1*X^2 + 559872*B^2*X^5 + 5505408*B^2*X^4 + 4292352*B^2*X^3 - 1897344*B^2*X^2 - 11197440*B*B1^2*X^5 - 14929920*B*B1^2*X^4 - 6220800*B*B1^2*X^3 - 7838208*B*B1*X^5 - 933120*B*B1*X^4 + 1617408*B*B1*X^3 - 311040*B*B1*X^2 - 4478976*B*X^5 + 373248*B*X^4 + 1741824*B*X^3 - 642816*B*X^2 - 3359232*B1^2*X^5 - 4478976*B1^2*X^4 - 1866240*B1^2*X^3 - 3359232*B1*X^5 - 1306368*B1*X^4 + 124416*B1*X^3 - 103680*B1*X^2 - 3359232*X^5 - 1306368*X^4 + 124416*X^3 - 103680*X^2) * rB1 +
      (198288*B^9*X^4 + 124416*B^9*X^3 - 6480*B^9*X^2 - 209952*B^8*B1*X^5 - 279936*B^8*B1*X^4 - 116640*B^8*B1*X^3 + 1586304*B^8*X^4 + 995328*B^8*X^3 - 51840*B^8*X^2 - 1259712*B^7*B1*X^5 - 1679616*B^7*B1*X^4 - 699840*B^7*B1*X^3 + 6345216*B^7*X^4 + 3981312*B^7*X^3 - 207360*B^7*X^2 - 3359232*B^6*B1*X^5 - 4478976*B^6*B1*X^4 - 1866240*B^6*B1*X^3 + 15863040*B^6*X^4 + 9953280*B^6*X^3 - 518400*B^6*X^2 - 4199040*B^5*B1*X^5 - 5598720*B^5*B1*X^4 - 2332800*B^5*B1*X^3 + 26967168*B^5*X^4 + 16920576*B^5*X^3 - 881280*B^5*X^2 + 31726080*B^4*X^4 + 19906560*B^4*X^3 - 1036800*B^4*X^2 + 8398080*B^3*B1*X^5 + 11197440*B^3*B1*X^4 + 4665600*B^3*B1*X^3 + 25380864*B^3*X^4 + 15925248*B^3*X^3 - 829440*B^3*X^2 + 13436928*B^2*B1*X^5 + 17915904*B^2*B1*X^4 + 7464960*B^2*B1*X^3 + 12690432*B^2*X^4 + 7962624*B^2*X^3 - 414720*B^2*X^2 + 10077696*B*B1*X^5 + 13436928*B*B1*X^4 + 5598720*B*B1*X^3 + 3172608*B*X^4 + 1990656*B*X^3 - 103680*B*X^2 + 3359232*B1*X^5 + 4478976*B1*X^4 + 1866240*B1*X^3) * rB2 +
      (69984*B^9*X^5 + 93312*B^9*X^4 + 38880*B^9*X^3 + 559872*B^8*X^5 + 746496*B^8*X^4 + 311040*B^8*X^3 + 2239488*B^7*X^5 + 2985984*B^7*X^4 + 1244160*B^7*X^3 + 5598720*B^6*X^5 + 7464960*B^6*X^4 + 3110400*B^6*X^3 + 9517824*B^5*X^5 + 12690432*B^5*X^4 + 5287680*B^5*X^3 + 11197440*B^4*X^5 + 14929920*B^4*X^4 + 6220800*B^4*X^3 + 8957952*B^3*X^5 + 11943936*B^3*X^4 + 4976640*B^3*X^3 + 4478976*B^2*X^5 + 5971968*B^2*X^4 + 2488320*B^2*X^3 + 1119744*B*X^5 + 1492992*B*X^4 + 622080*B*X^3) * rB3 +
      (19440*B^10*X^2 + 194400*B^9*X^2 + 972000*B^8*X^2 + 3110400*B^7*X^2 + 6998400*B^6*X^2 + 11508480*B^5*X^2 + 13996800*B^4*X^2 + 12441600*B^3*X^2 + 7776000*B^2*X^2 + 3110400*B*X^2 + 622080*X^2) * rA0 +
      (23328*B^10*X^3 - 40824*B^10*X^2 + 233280*B^9*X^3 - 408240*B^9*X^2 + 1166400*B^8*X^3 - 2041200*B^8*X^2 + 3732480*B^7*X^3 - 6531840*B^7*X^2 + 8398080*B^6*X^3 - 14696640*B^6*X^2 + 13810176*B^5*X^3 - 24167808*B^5*X^2 + 16796160*B^4*X^3 - 29393280*B^4*X^2 + 14929920*B^3*X^3 - 26127360*B^3*X^2 + 9331200*B^2*X^3 - 16329600*B^2*X^2 + 3732480*B*X^3 - 6531840*B*X^2 + 746496*X^3 - 1306368*X^2) * rA1 +
      (297432*B^10*X^4 + 186624*B^10*X^3 - 9720*B^10*X^2 + 2974320*B^9*X^4 + 1866240*B^9*X^3 - 97200*B^9*X^2 + 14871600*B^8*X^4 + 9331200*B^8*X^3 - 486000*B^8*X^2 + 47589120*B^7*X^4 + 29859840*B^7*X^3 - 1555200*B^7*X^2 + 107075520*B^6*X^4 + 67184640*B^6*X^3 - 3499200*B^6*X^2 + 176079744*B^5*X^4 + 110481408*B^5*X^3 - 5754240*B^5*X^2 + 214151040*B^4*X^4 + 134369280*B^4*X^3 - 6998400*B^4*X^2 + 190356480*B^3*X^4 + 119439360*B^3*X^3 - 6220800*B^3*X^2 + 118972800*B^2*X^4 + 74649600*B^2*X^3 - 3888000*B^2*X^2 + 47589120*B*X^4 + 29859840*B*X^3 - 1555200*B*X^2 + 9517824*X^4 + 5971968*X^3 - 311040*X^2) * rA2 +
      (104976*B^10*X^5 + 139968*B^10*X^4 + 58320*B^10*X^3 + 1049760*B^9*X^5 + 1399680*B^9*X^4 + 583200*B^9*X^3 + 5248800*B^8*X^5 + 6998400*B^8*X^4 + 2916000*B^8*X^3 + 16796160*B^7*X^5 + 22394880*B^7*X^4 + 9331200*B^7*X^3 + 37791360*B^6*X^5 + 50388480*B^6*X^4 + 20995200*B^6*X^3 + 62145792*B^5*X^5 + 82861056*B^5*X^4 + 34525440*B^5*X^3 + 75582720*B^4*X^5 + 100776960*B^4*X^4 + 41990400*B^4*X^3 + 67184640*B^3*X^5 + 89579520*B^3*X^4 + 37324800*B^3*X^3 + 41990400*B^2*X^5 + 55987200*B^2*X^4 + 23328000*B^2*X^3 + 16796160*B*X^5 + 22394880*B*X^4 + 9331200*B*X^3 + 3359232*X^5 + 4478976*X^4 + 1866240*X^3) * rA3

theorem final_ord : ∀ B A : ℚ⟦X⟧, constantCoeff B = 0 → B ^ 3 + 3 * B ^ 2 + 6 * B = 6 * X → 2 * A = B ^ 2 → ∀ n : ℕ, 3 ≤ n → 5 * (6 * (n : ℚ) - 13) * (n : ℚ) * ((n : ℚ) - 1) * coeff n A + 3 * (24 * (n : ℚ) ^ 2 - 88 * (n : ℚ) + 73) * ((n : ℚ) - 1) * coeff (n - 1) A + (3 * (n : ℚ) - 7) * (3 * (n : ℚ) - 8) * (6 * (n : ℚ) - 7) * coeff (n - 2) A = 0 := by
  intro B A hB0 hB hA n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hk := key B A hB0 hB hA
  have hC : X ^ 0 * ((65 : ℚ⟦X⟧) * (X * d⁄dX ℚ A) + (-95 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ A)) + (30 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ A)))) + X ^ 1 * ((27 : ℚ⟦X⟧) * (X * d⁄dX ℚ A) + (-120 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ A)) + (72 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ A)))) + X ^ 2 * ((10 : ℚ⟦X⟧) * A + (-33 : ℚ⟦X⟧) * (X * d⁄dX ℚ A) + (-9 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ A)) + (54 : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ A)))) = X ^ 0 * (((65 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ A) + ((-95 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ A)) + ((30 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ A)))) + X ^ 1 * (((27 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ A) + ((-120 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ A)) + ((72 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ A)))) + X ^ 2 * (((10 : ℤ) : ℚ⟦X⟧) * A + ((-33 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ A) + ((-9 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ A)) + ((54 : ℤ) : ℚ⟦X⟧) * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ A)))) := by push_cast; ring
  have hQ : ((-5 : ℚ⟦X⟧) * X ^ 2 : ℚ⟦X⟧) = ((-5 : ℤ) : ℚ⟦X⟧) * X ^ 2 := by push_cast; ring
  rw [hC, hQ] at hk
  have hc := congrArg (coeff (m + 3)) hk
  have c1 : ∀ N : ℕ, coeff N (X * d⁄dX ℚ A) = (N : ℚ) * coeff N A := coeff_X_mul_deriv A
  have c2 : ∀ N : ℕ, coeff N (X * d⁄dX ℚ (X * d⁄dX ℚ A)) = (N : ℚ) ^ 2 * coeff N A := fun N => by
    rw [coeff_X_mul_deriv, c1]; ring
  have c3 : ∀ N : ℕ, coeff N (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ A))) = (N : ℚ) ^ 3 * coeff N A := fun N => by
    rw [coeff_X_mul_deriv, c2]; ring
  have x0 : ∀ F : ℚ⟦X⟧, coeff (m + 3) (X ^ 0 * F) = coeff (m + 3) F :=
    fun F => coeff_X_pow_mul F 0 (m + 3)
  have x1 : ∀ F : ℚ⟦X⟧, coeff (m + 3) (X ^ 1 * F) = coeff (m + 2) F :=
    fun F => coeff_X_pow_mul F 1 (m + 2)
  have x2 : ∀ F : ℚ⟦X⟧, coeff (m + 3) (X ^ 2 * F) = coeff (m + 1) F :=
    fun F => coeff_X_pow_mul F 2 (m + 1)
  have q2 : coeff (m + 3) (((-5 : ℤ) : ℚ⟦X⟧) * X ^ 2) = 0 := by
    rw [coeff_intCast_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have c1' : ∀ N : ℕ, coeff N (X * d⁄dX ℚ A) = (N : ℚ) ^ 1 * coeff N A := fun N => by rw [c1]; ring
  simp only [map_add, x0, x1, x2, coeff_intCast_mul, c1', c2, c3, q2, add_zero, map_zero] at hc
  rw [show m + 3 - 1 = m + 2 by omega]
  rw [show m + 3 - 2 = m + 1 by omega]
  push_cast at hc ⊢
  linear_combination hc

theorem final : type_of% @OMA.S_oeis_a144637.main := by
  intro B A hB0 hB hA n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h := final_ord B A hB0 hB hA (m + 3) hn
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega] at h ⊢
  rw [show m + 3 = (m + 2) + 1 by omega, Nat.factorial_succ, show m + 2 = (m + 1) + 1 by omega,
    Nat.factorial_succ]
  push_cast at h ⊢
  linear_combination ((m + 1).factorial : ℚ) * h

end P144637

theorem OMA.solution : type_of% @OMA.S_oeis_a144637.main := P144637.final
