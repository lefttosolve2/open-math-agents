import OMAStatements.S_mo_446022
import Mathlib

/-!
Disproof in dimension `d = 1` with `g = cos` and `γ = 1/2`. The function `x ↦ cos |x|` is positive
definite on `ℝ` (`cos (s - t) = cos s cos t + sin s sin t`, so the quadratic form is a sum of two
squares). But `x ↦ cos √|x|` is not: at the points `0, (3π/4)², (5π/4)²` the pairwise values of
`√|xᵢ - xⱼ|` are `3π/4, 5π/4, π`, the matrix is `[[1, -r, -r], [-r, 1, -1], [-r, -1, 1]]` with
`r = √2/2`, and the vector `(√2, 1, 1)` gives the quadratic form `-2 < 0`.
-/

open OMA.S_mo_446022

namespace PF12_mo_446022

abbrev E1 := EuclideanSpace ℝ (Fin 1)

noncomputable def p (t : ℝ) : E1 := EuclideanSpace.single 0 t

theorem norm_E1 (v : E1) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

theorem rp (s t : ℝ) : ‖p s - p t‖ ^ (1 / 2 : ℝ) = √|s - t| := by
  rw [← Real.sqrt_eq_rpow, norm_E1]
  simp [p]

theorem sqabs (a u : ℝ) (ha : 0 ≤ a) (hu : u = a ^ 2 ∨ u = -a ^ 2) : √|u| = a := by
  rcases hu with rfl | rfl
  · rw [abs_of_nonneg (by positivity), Real.sqrt_sq ha]
  · rw [abs_neg, abs_of_nonneg (by positivity), Real.sqrt_sq ha]

theorem cos_pd : IsPositiveDefinite (fun x : E1 => Real.cos ‖x‖) := by
  intro n x
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext i j
    simp [Matrix.conjTranspose_apply, norm_sub_rev]
  · have key : star v ⬝ᵥ Matrix.mulVec (Matrix.of fun i j => Real.cos ‖x i - x j‖) v =
        (∑ i, v i * Real.cos (x i 0)) ^ 2 + (∑ i, v i * Real.sin (x i 0)) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, norm_E1, PiLp.sub_apply,
        Real.cos_abs, Real.cos_sub, star_trivial]
      rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [key]
    positivity

end PF12_mo_446022

open PF12_mo_446022

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446022.main) := by
  intro H
  have hM := H 1 one_pos Real.cos (1 / 2) (by norm_num) (by norm_num)
    (Real.continuous_cos.comp continuous_norm) cos_pd 3
    ![p 0, p ((3 * Real.pi / 4) ^ 2), p ((5 * Real.pi / 4) ^ 2)]
  have h := hM.dotProduct_mulVec_nonneg ![√2, 1, 1]
  have hpi := Real.pi_pos
  have e01 : √|0 - (3 * Real.pi / 4) ^ 2| = 3 * Real.pi / 4 :=
    sqabs _ _ (by positivity) (Or.inr (by ring))
  have e10 : √|(3 * Real.pi / 4) ^ 2 - 0| = 3 * Real.pi / 4 :=
    sqabs _ _ (by positivity) (Or.inl (by ring))
  have e02 : √|0 - (5 * Real.pi / 4) ^ 2| = 5 * Real.pi / 4 :=
    sqabs _ _ (by positivity) (Or.inr (by ring))
  have e20 : √|(5 * Real.pi / 4) ^ 2 - 0| = 5 * Real.pi / 4 :=
    sqabs _ _ (by positivity) (Or.inl (by ring))
  have e12 : √|(3 * Real.pi / 4) ^ 2 - (5 * Real.pi / 4) ^ 2| = Real.pi :=
    sqabs _ _ hpi.le (Or.inr (by ring))
  have e21 : √|(5 * Real.pi / 4) ^ 2 - (3 * Real.pi / 4) ^ 2| = Real.pi :=
    sqabs _ _ hpi.le (Or.inl (by ring))
  have c3 : Real.cos (3 * Real.pi / 4) = -(√2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]
  have c5 : Real.cos (5 * Real.pi / 4) = -(√2 / 2) := by
    rw [show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_four]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.of_apply, rp, sub_self,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, star_trivial, e01, e10, e02, e20, e12, e21, c3, c5, Real.cos_pi,
    abs_zero, Real.sqrt_zero, Real.cos_zero] at h
  have hz : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  simp only [norm_zero, hz, Real.cos_zero] at h
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith [h2]
