import OMAStatements.S_mo_199752

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_199752.main := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · change (X ^ 2 + C (1 : ℚ)).natDegree ∈ Finset.Icc 1 3
      rw [natDegree_X_pow_add_C]
      decide
    · intro x hx
      have e : x ^ 2 + 1 = 0 := by simpa [Polynomial.IsRoot] using hx
      nlinarith [sq_nonneg x]
  ·
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    have hI : (C Complex.I : ℂ[X]) ^ 2 = -1 := by
      rw [← C_pow, Complex.I_sq, C_neg, C_1]
    calc
      (X : ℂ[X]) ^ 2 + 1 = X ^ 2 - (C Complex.I) ^ 2 := by rw [hI, sub_neg_eq_add]
      _ = (X + C Complex.I) * (X - C Complex.I) := by ring
  · intro H
    let k : ℤ := (H : ℤ) + 1
    let u : ℂ := k - (k + 1) * Complex.I
    let v : ℂ := 1 - k + k * Complex.I
    have h₁ : H < k.natAbs := by
      change H < ((Nat.succ H : ℕ) : ℤ).natAbs
      rw [Int.natAbs_natCast]
      exact Nat.lt_succ_self H
    have h₂ : H < (k + 1).natAbs := by
      simp only [k, ← Int.natCast_succ, Int.natAbs_natCast]
      omega
    refine ⟨k, k - 1, k + 1, k, u, v, h₁.trans_le (le_max_left ..),
      h₂.trans_le (le_max_left ..), ?_, ?_, ?_⟩
    · intro r s he
      have hr := congrArg Complex.re he
      have hi := congrArg Complex.im he
      simp [u, v, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
        Complex.add_im, Complex.sub_im] at hr hi
      have hr0 : (r : ℝ) = 0 := by
        linear_combination (k : ℝ) * hr + ((k : ℝ) - 1) * hi
      have hs0 : (s : ℝ) = 0 := by
        linear_combination ((k : ℝ) + 1) * hr + (k : ℝ) * hi
      exact ⟨by exact_mod_cast hr0, by exact_mod_cast hs0⟩
    · simp only [u, v, Int.cast_sub, Int.cast_add, Int.cast_one, map_add, map_sub, map_mul, map_one]
      ring
    · simp only [u, v, Int.cast_sub, Int.cast_add, Int.cast_one, star_add, star_sub, star_mul,
        star_one, star_intCast, show star Complex.I = -Complex.I from Complex.conj_I, map_add, map_sub,
        map_mul, map_one, map_neg]
      ring
