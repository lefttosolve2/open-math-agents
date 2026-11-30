import OMAStatements.S_oeis_a026672
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a026672.main := by
  intro S c G h1 _ h2 h3 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (-256*X^6 + 1024*X^7 + 256*X^8)*G = 128*X^5 - 640*X^6 + 256*X^7 + (-128*X^5 + 384*X^6)*S := by grind
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (-X + 11*X^2 - 39*X^3 + 41*X^4 + 12*X^5) + G * (-1 + 10*X - 27*X^2 + 8*X^3 + 18*X^4) = -2*X + 6*X^2 + 6*X^3 :=
    mul_left_cancel₀ (show (X^10*(-65536) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (-256*X^5 + 1792*X^6 - 3072*X^7)*e2 - (-1280*X^4 + 10240*X^5 - 19968*X^6)*hD + (16384*X^10 - 98304*X^11 + 147456*X^12)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have d1 := congrArg (d⁄dX ℚ) h
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at d1
  have h : (d⁄dX ℚ) (d⁄dX ℚ G) * (-X^2 + 8*X^3 - 15*X^4 - 4*X^5) + d⁄dX ℚ G * (4*X - 22*X^2 + 24*X^3 - 2*X^4) + G * (6 - 32*X + 12*X^2 + 12*X^3) = 10*X + 6*X^2 :=
    mul_left_cancel₀ (show (-1 + 3*X : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (6)*h + (-X)*d1)
  have h := congrArg (coeff (m+3)) h
  rcases m with _|_|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
