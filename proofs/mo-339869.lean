import OMAStatements.S_mo_339869

-- With e = ε (e² = 0) and Frobenius additive in characteristic p, both sides of the
-- associativity equal X + Y + Z + e (X Y^p + X Z^p + Y Z^p). Evaluating at X ↦ 1, Y ↦ T in
-- (k[ε])[T], the coefficient of T^p is ε on one side and 0 on the other.

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_339869.main := by
  intro k _ p hp _ F
  have hp2 : 2 ≤ p := hp.out.two_le
  have hinj : Function.Injective (algebraMap k (DualNumber k)) := by
    intro a b h
    rw [TrivSqZeroExt.algebraMap_eq_inl] at h
    exact TrivSqZeroExt.inl_injective h
  haveI : CharP (DualNumber k) p := charP_of_injective_algebraMap hinj p
  set e : MvPolynomial (Fin 3) (DualNumber k) := C DualNumber.eps with he
  have hee : e * e = 0 := by rw [he, ← map_mul, DualNumber.eps_mul_eps, map_zero]
  have hep : e ^ p = 0 := by
    obtain ⟨m, hm⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
    rw [hm, pow_add, sq, hee, mul_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (X 0 + X 1 + e * X 0 * X 1 ^ p) + X 2 + e * (X 0 + X 1 + e * X 0 * X 1 ^ p) * X 2 ^ p =
      X 0 + (X 1 + X 2 + e * X 1 * X 2 ^ p) + e * X 0 * (X 1 + X 2 + e * X 1 * X 2 ^ p) ^ p
    rw [add_pow_char, add_pow_char, mul_pow, mul_pow, hep]
    linear_combination (X 0 * X 1 ^ p * X 2 ^ p) * hee
  · show X 0 + 0 + e * X 0 * 0 ^ p = X 0
    rw [zero_pow (by omega)]
    ring
  · show 0 + X 0 + e * 0 * X 0 ^ p = X 0
    ring
  · intro h
    have h1 := congrArg (fun q => (aeval (fun i : Fin 3 =>
      if i = 0 then (1 : Polynomial (DualNumber k)) else Polynomial.X) q).coeff p) h
    simp only [F] at h1
    have hp0 : p ≠ 0 := by omega
    have hp1 : (1 : ℕ) ≠ p := by omega
    simp [Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, hp0, hp1] at h1
    have h2 := congrArg TrivSqZeroExt.snd h1
    simp at h2
