import OMAStatements.S_mo_345726
import Mathlib

open OMA.S_mo_345726

theorem OMA.solution : type_of% @OMA.S_mo_345726.main := by
  let u : ℝ := (1 + Real.sqrt 5) / 2
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_gt : (2 : ℝ) < Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg 5, hs5]
  refine ⟨u, ⟨1 / 2, 1 / 2, by push_cast [u]; ring⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨Polynomial.X ^ 2 - (Polynomial.X + 1), ?_, ?_⟩
    · apply (Polynomial.monic_X_pow 2).sub_of_left
      have h1 : (Polynomial.X + 1 : Polynomial ℤ).degree ≤ 1 :=
        le_trans (Polynomial.degree_add_le _ _) (by simp)
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt h1 (by decide)
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_pow,
        Polynomial.eval₂_one, Polynomial.eval₂_X, u]
      nlinarith [hs5]
  · have hu_inv : u⁻¹ = (Real.sqrt 5 - 1) / 2 := by
      apply inv_eq_of_mul_eq_one_right
      dsimp [u]
      nlinarith [hs5]
    refine ⟨Polynomial.X ^ 2 + (Polynomial.X - 1), ?_, ?_⟩
    · apply (Polynomial.monic_X_pow 2).add_of_left
      have h1 : (Polynomial.X - 1 : Polynomial ℤ).degree ≤ 1 :=
        le_trans (Polynomial.degree_sub_le _ _) (by simp)
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt h1 (by decide)
    · rw [hu_inv]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
        Polynomial.eval₂_one, Polynomial.eval₂_X]
      nlinarith [hs5]
  · dsimp [u]; linarith
  · dsimp [u]; linarith
