import OMAStatements.S_mo_345726
import Mathlib

-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_345726.main := by
  let u : ℝ := (1 + Real.sqrt 5) / 2
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hgt : 1 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hu_eq : u ^ 2 - (u + 1) = 0 := by
    dsimp only [u]
    rw [show ((1 + Real.sqrt 5) / 2) ^ 2 - ((1 + Real.sqrt 5) / 2 + 1) =
      (Real.sqrt 5 ^ 2 - 5) / 4 by ring, hsq]
    norm_num
  have hu_gt : 1 < u := by dsimp only [u]; linarith
  have hu_lt : u < Real.sqrt 5 := by dsimp only [u]; linarith
  have hu_int : IsIntegral ℤ u := by
    refine ⟨Polynomial.X ^ 2 - (Polynomial.X + Polynomial.C 1), ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub (n := 2) (by
        rw [Polynomial.degree_X_add_C]
        exact WithBot.coe_lt_coe.mpr (by omega))
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_X, map_one, Polynomial.eval₂_one]
      exact hu_eq
  have hu_inv : u⁻¹ = u - 1 := by
    have hu_ne : u ≠ 0 := by linarith
    apply mul_left_cancel₀ hu_ne
    rw [mul_inv_cancel₀ hu_ne]
    linarith [show u * (u - 1) - 1 = u ^ 2 - (u + 1) by ring]
  refine ⟨u, ?_, hu_int, by rw [hu_inv]; exact hu_int.sub isIntegral_one, hu_gt, hu_lt⟩
  refine ⟨1 / 2, 1 / 2, ?_⟩
  dsimp only [u]
  push_cast
  ring
