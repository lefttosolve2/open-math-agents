import OMAStatements.S_mo_446022
import Mathlib

namespace OMA.P446022

open OMA.S_mo_446022 Real

theorem cos_pd : PosDefFun (fun x : EuclideanSpace ℝ (Fin 1) => Real.cos ‖x‖) := by
  intro n x c
  have key : ∀ i j, Real.cos ‖x i - x j‖ =
      Real.cos (x i 0) * Real.cos (x j 0) + Real.sin (x i 0) * Real.sin (x j 0) := by
    intro i j
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, Real.cos_abs]
    simp [Real.cos_sub]
  have h : ∑ i, ∑ j, c i * c j * Real.cos ‖x i - x j‖ =
      (∑ i, c i * Real.cos (x i 0)) ^ 2 + (∑ i, c i * Real.sin (x i 0)) ^ 2 := by
    simp only [key, sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h]; positivity

noncomputable def a : Fin 3 → ℝ := ![0, π ^ 2 / 2, π ^ 2]

noncomputable def pts : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun i => EuclideanSpace.single 0 (a i)

theorem r1 : (π ^ 2 / 2) ^ (1 / 2 : ℝ) = π / √2 := by
  rw [← Real.sqrt_eq_rpow, Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_sq Real.pi_pos.le]

theorem r2 : (π ^ 2) ^ (1 / 2 : ℝ) = π := by
  rw [← Real.sqrt_eq_rpow, Real.sqrt_sq Real.pi_pos.le]

theorem C_neg : Real.cos (π / √2) < 0 := by
  have h2 : (1:ℝ) < √2 := by
    rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3 : √2 < 2 := by
    rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs : 0 < √2 := by positivity
  apply Real.cos_neg_of_pi_div_two_lt_of_lt
  · rw [lt_div_iff₀ hs]; nlinarith [Real.pi_pos]
  · rw [div_lt_iff₀ hs]; nlinarith [Real.pi_pos]

theorem hn (i j : Fin 3) : ‖pts i - pts j‖ = |a i - a j| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
  simp [pts]

theorem v0 (i : Fin 3) : Real.cos (‖pts i - pts i‖ ^ (1 / 2 : ℝ)) = 1 := by
  simp

theorem v1 : Real.cos (‖pts 0 - pts 1‖ ^ (1 / 2 : ℝ)) = Real.cos (π / √2) ∧
    Real.cos (‖pts 1 - pts 0‖ ^ (1 / 2 : ℝ)) = Real.cos (π / √2) ∧
    Real.cos (‖pts 1 - pts 2‖ ^ (1 / 2 : ℝ)) = Real.cos (π / √2) ∧
    Real.cos (‖pts 2 - pts 1‖ ^ (1 / 2 : ℝ)) = Real.cos (π / √2) ∧
    Real.cos (‖pts 0 - pts 2‖ ^ (1 / 2 : ℝ)) = -1 ∧
    Real.cos (‖pts 2 - pts 0‖ ^ (1 / 2 : ℝ)) = -1 := by
  have hp : 0 < π ^ 2 := by positivity
  have e1 : |(0:ℝ) - π ^ 2 / 2| = π ^ 2 / 2 := by rw [abs_of_neg (by linarith)]; ring
  have e2 : |(π ^ 2 / 2 : ℝ) - 0| = π ^ 2 / 2 := by rw [abs_of_pos (by linarith)]; ring
  have e3 : |(π ^ 2 / 2 : ℝ) - π ^ 2| = π ^ 2 / 2 := by rw [abs_of_neg (by linarith)]; ring
  have e4 : |(π ^ 2 : ℝ) - π ^ 2 / 2| = π ^ 2 / 2 := by rw [abs_of_pos (by linarith)]; ring
  have e5 : |(0:ℝ) - π ^ 2| = π ^ 2 := by rw [abs_of_neg (by linarith)]; ring
  have e6 : |(π ^ 2 : ℝ) - 0| = π ^ 2 := by rw [abs_of_pos (by linarith)]; ring
  simp only [hn, a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, e1, e2, e3, e4, e5, e6, r1, r2, Real.cos_pi]
  simp

end OMA.P446022

open OMA.P446022 Real in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446022.main) := by
  intro hmain
  have h := hmain 1 Real.cos Real.continuous_cos.continuousOn cos_pd (1 / 2) (by norm_num)
    (by norm_num) 3 pts ![1, -2 * Real.cos (π / √2), 1]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := v1
  simp only [Fin.sum_univ_three, v0, h1, h2, h3, h4, h5, h6, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
  nlinarith [C_neg, sq_nonneg (Real.cos (π / √2))]

