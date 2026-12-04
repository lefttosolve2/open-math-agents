import OMAStatements.S_mo_376639

-- Problem: Eigenvalues and eigenvectors of the exceptional simple Lie group E6, E7, E8
-- Upstream: formal-conjectures statements/mo-376639.lean:0 (declaration OMA.S_mo_376639.main)
-- Credit: @shenxicao (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
The characteristic matrix of the `E6` Cartan matrix is written out explicitly and its
determinant is expanded by cofactors (`det_succ_row_zero`) and normalised by `ring`.
Over `ℝ` (`charpoly_map`), with `s = √(2+√3)`, `t = √(2-√3)` and `s² = 2+√3`, `t² = 2-√3`,
`(√3)² = 3`: `(X-2+s)(X-2-s)(X-2+t)(X-2-t) = ((X-2)²-2)² - 3 = X⁴-8X³+20X²-16X+1`.
-/

namespace OMA.MO376639
open Polynomial OMA.S_mo_376639

theorem charmatrix_eq : Matrix.charmatrix cartanE6 =
    !![X - 2, 1, 0, 0, 0, 0;
      1, X - 2, 1, 0, 0, 0;
      0, 1, X - 2, 1, 0, 1;
      0, 0, 1, X - 2, 1, 0;
      0, 0, 0, 1, X - 2, 0;
      0, 0, 1, 0, 0, X - 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cartanE6]

set_option maxHeartbeats 4000000 in
theorem charpoly_Z : cartanE6.charpoly =
    (X - 1) * (X - 3) * (X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1) := by
  rw [Matrix.charpoly, charmatrix_eq]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem charpoly_R : (cartanE6.map (Int.castRingHom ℝ)).charpoly =
    (X - C 1) * (X - C 3) *
      (X - C (2 - √(2 + √3))) * (X - C (2 - √(2 - √3))) *
      (X - C (2 + √(2 - √3))) * (X - C (2 + √(2 + √3))) := by
  rw [Matrix.charpoly_map, charpoly_Z]
  have hr : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ (√3 : ℝ) := Real.sqrt_nonneg _
  have hr2 : (√3 : ℝ) ≤ 2 := by nlinarith
  have hs : (√(2 + √3) : ℝ) ^ 2 = 2 + √3 := Real.sq_sqrt (by positivity)
  have ht : (√(2 - √3) : ℝ) ^ 2 = 2 - √3 := Real.sq_sqrt (by linarith)
  have h1 : (C (√(2 + √3)) : ℝ[X]) ^ 2 = 2 + C √3 := by
    rw [← map_pow, hs, map_add, map_ofNat]
  have h2 : (C (√(2 - √3)) : ℝ[X]) ^ 2 = 2 - C √3 := by
    rw [← map_pow, ht, map_sub, map_ofNat]
  have h3 : (C (√3) : ℝ[X]) ^ 2 = 3 := by
    rw [← map_pow, hr, map_ofNat]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat, map_sub, map_add, map_one,
    map_ofNat]
  linear_combination (X - 1) * (X - 3) *
    (((X - 2) ^ 2 - C (√(2 - √3)) ^ 2) * h1 + ((X - 2) ^ 2 - 2 - C √3) * h2 + h3)

theorem solution_main' : type_of% @OMA.S_mo_376639.main := ⟨charpoly_Z, charpoly_R⟩

end OMA.MO376639

theorem OMA.solution : type_of% @OMA.S_mo_376639.main := OMA.MO376639.solution_main'
