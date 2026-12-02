import OMAStatements.S_mo_208158
import Mathlib

/-!
Proof of mo-208158. `z₀ ≠ 0`, since otherwise `a x₀² + b y₀² = 0` with `a, b > 0` forces
`x₀ = y₀ = 0`. With `S = a x₀² + b y₀² = z₀²`, the determinant is `-2 a² b² z₀³`. Writing
`P = a x₀ x + b y₀ y`, the image vector is `(ab (z₀ z - P), ab (x₀ y - y₀ x), P + z₀ z)` and
`P² + ab (x₀ y - y₀ x)² = (a x² + b y²) S`, which gives the identity.
-/

open OMA.S_mo_208158

theorem OMA.solution : type_of% @OMA.S_mo_208158.main := by
  intro a b x₀ y₀ z₀ hb hab hne h
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hz : z₀ ≠ 0 := by
    intro hz
    subst hz
    apply hne
    have hx : x₀ ^ 2 = 0 := by nlinarith [sq_nonneg x₀, sq_nonneg y₀]
    have hy : y₀ ^ 2 = 0 := by nlinarith [sq_nonneg x₀, sq_nonneg y₀]
    exact ⟨pow_eq_zero_iff (by norm_num) |>.1 hx, pow_eq_zero_iff (by norm_num) |>.1 hy, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [ha0, hb0, hz]
  · have hd : (!![-(a * b) * (a * x₀), -(a * b) * (b * y₀), a * b * z₀;
        -(a * b * y₀), a * b * x₀, 0;
        a * x₀, b * y₀, z₀] : Matrix (Fin 3) (Fin 3) ℤ).det = -2 * a ^ 2 * b ^ 2 * z₀ ^ 3 := by
      rw [Matrix.det_fin_three]
      simp
      linear_combination (-2 * a ^ 2 * b ^ 2 * z₀) * h
    rw [hd]
    simp [ha0, hb0, hz]
  · intro x y z
    simp [f₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination (a * b * (a * x ^ 2 + b * y ^ 2)) * h
