import OMAStatements.S_mo_446022
import Mathlib

open OMA.S_mo_446022

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446022.main) := by
  intro h
  have norm_R1 : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ = |x 0| := by
    intro x; rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
  have hpd : IsPositiveDefinite (fun x : EuclideanSpace ℝ (Fin 1) => Real.cos ‖x‖) := by
    intro n x
    let A : Matrix (Fin n) (Fin 2) ℝ :=
      Matrix.of fun i k => if k = 0 then Real.cos (x i 0) else Real.sin (x i 0)
    have hA : (Matrix.of fun i j => Real.cos ‖x i - x j‖) = A * A.conjTranspose := by
      ext i j
      simp [A, Matrix.mul_apply, Fin.sum_univ_two, norm_R1, Real.cos_abs, Real.cos_sub]
    rw [hA]
    exact Matrix.posSemidef_self_mul_conjTranspose A
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 1) => Real.cos ‖x‖) := by fun_prop
  have H := h 1 one_pos Real.cos (1/2) (by norm_num) (by norm_num) hc hpd 3
    (fun i => EuclideanSpace.single 0 (![0, Real.pi ^ 2, 2 * Real.pi ^ 2] i))
  have key := H.dotProduct_mulVec_nonneg ![1, 2, 1]
  have hr : ∀ a : ℝ, 0 ≤ a → a ^ (1/2 : ℝ) = Real.sqrt a := fun a _ => (Real.sqrt_eq_rpow a).symm
  have hpi := Real.pi_pos
  have e1 : (Real.pi ^ 2) ^ (2⁻¹ : ℝ) = Real.pi := by
    rw [← one_div, hr _ (by positivity), Real.sqrt_sq hpi.le]
  have e2 : (2 * Real.pi ^ 2) ^ (2⁻¹ : ℝ) = Real.pi * Real.sqrt 2 := by
    rw [← one_div, hr _ (by positivity), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq hpi.le, mul_comm]
  have a1 : |Real.pi ^ 2 - 2 * Real.pi ^ 2| = Real.pi ^ 2 := by
    rw [abs_of_nonpos (by nlinarith)]; ring
  have a2 : |2 * Real.pi ^ 2 - Real.pi ^ 2| = Real.pi ^ 2 := by
    rw [abs_of_nonneg (by nlinarith)]; ring
  have s2a : Real.sqrt 2 < 3/2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have s2b : 1/2 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hcneg : Real.cos (Real.pi * Real.sqrt 2) < 0 := by
    apply Real.cos_neg_of_pi_div_two_lt_of_lt <;> nlinarith
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, norm_R1] at key
  rw [a1, a2, e1, e2, Real.cos_pi] at key
  linarith
