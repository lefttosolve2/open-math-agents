import OMAStatements.S_mo_98197
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

-- Problem: q0 = (Tr S)^2 - 4 sigma_2(S) is nonnegative on singular symmetric 3x3 matrices
-- (MathOverflow 98197)
-- Credit: @yhay81
-- S is real symmetric, so its characteristic polynomial is (t - l0)(t - l1)(t - l2) with real l_i.
-- Evaluating at t = 1, -1 and using trace and det gives q0 = (l0+l1+l2)^2 - 4(l0l1+l1l2+l0l2),
-- and det S = l0 l1 l2 = 0 makes one l_i zero, so q0 is a square.

namespace OMA.P98197

open OMA.S_mo_98197 Polynomial

theorem charpoly_eval (S : Matrix (Fin 3) (Fin 3) ℝ) (hA : S.IsHermitian) (t : ℝ) :
    (Matrix.scalar (Fin 3) t - S).det =
      (t - hA.eigenvalues 0) * (t - hA.eigenvalues 1) * (t - hA.eigenvalues 2) := by
  rw [← Matrix.eval_charpoly, hA.charpoly_eq]
  simp [Fin.prod_univ_three, eval_prod]

end OMA.P98197

open OMA.S_mo_98197 OMA.P98197 in
theorem OMA.solution : type_of% @OMA.S_mo_98197.main := by
  intro S hS hdet
  have hA : S.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hS
  have hs : ∀ i j, S j i = S i j := fun i j => by
    have := congrFun (congrFun hS i) j
    simpa [Matrix.transpose_apply] using this
  have h1 := charpoly_eval S hA 1
  have h2 := charpoly_eval S hA (-1)
  have h0 := charpoly_eval S hA 0
  simp only [Matrix.det_fin_three, Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply] at h1 h2 h0
  simp only [Fin.isValue, if_true, show ((0 : Fin 3) = 1) = False by decide,
    show ((0 : Fin 3) = 2) = False by decide, show ((1 : Fin 3) = 0) = False by decide,
    show ((1 : Fin 3) = 2) = False by decide, show ((2 : Fin 3) = 0) = False by decide,
    show ((2 : Fin 3) = 1) = False by decide, if_false] at h1 h2 h0
  rw [Matrix.det_fin_three] at hdet
  rw [hs 1 0, hs 2 0, hs 2 1] at h1 h2 h0 hdet
  set a := hA.eigenvalues 0
  set b := hA.eigenvalues 1
  set c := hA.eigenvalues 2
  have hq : q0 S = (a + b + c) ^ 2 - 4 * (a * b + b * c + a * c) := by
    unfold q0
    rw [hs 1 0, hs 2 0, hs 2 1]
    linear_combination (-(S 0 0 + S 1 1 + S 2 2 + (a + b + c)) / 2 - 2) * h1 +
      (-(S 0 0 + S 1 1 + S 2 2 + (a + b + c)) / 2 + 2) * h2 +
      (S 0 0 + S 1 1 + S 2 2 + (a + b + c)) * h0
  have habc : a * b * c = 0 := by linear_combination h0 + hdet
  rw [hq]
  rcases mul_eq_zero.1 habc with h | h
  · rcases mul_eq_zero.1 h with h | h
    · rw [h]; nlinarith [sq_nonneg (b - c)]
    · rw [h]; nlinarith [sq_nonneg (a - c)]
  · rw [h]; nlinarith [sq_nonneg (a - b)]
