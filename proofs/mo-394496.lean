import OMAStatements.S_mo_394496
import Mathlib

open Matrix OMA.S_mo_394496

private noncomputable def R : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 1 / 2, 1 / 2; 0, 0, 1]
private def U : Matrix (Fin 3) (Fin 3) ℝ := !![1, 2, 1; 0, 1, 1; 0, 0, 1]
private def V : Matrix (Fin 3) (Fin 3) ℝ := !![1, -2, 1; 0, 1, -1; 0, 0, 1]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394496.main) := by
  intro h
  have UV : U * V = 1 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [U, V, mul_apply, Fin.sum_univ_three]
  have VU : V * U = 1 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [U, V, mul_apply, Fin.sum_univ_three]
  have dec : (2 : ℝ) • (R - 1) = U * diagonal ![-2, -1, 0] * U⁻¹ := by
    rw [inv_eq_right_inv UV]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [R, U, V, mul_apply, Fin.sum_univ_three, vecMul_diagonal]
  have hP : transition R 2 = !![Real.exp (-2), 2 * Real.exp (-1) - 2 * Real.exp (-2), Real.exp (-2) - 2 * Real.exp (-1) + 1;
      0, Real.exp (-1), 1 - Real.exp (-1); 0, 0, 1] := by
    have hv : (fun i => NormedSpace.exp ((![-2, -1, 0] : Fin 3 → ℝ) i)) = ![Real.exp (-2), Real.exp (-1), 1] := by
      funext i; rw [← Real.exp_eq_exp_ℝ]; fin_cases i <;> simp
    rw [transition, dec, exp_conj _ _ ⟨⟨U, V, UV, VU⟩, rfl⟩, exp_diagonal, inv_eq_right_inv UV, Pi.exp_def, hv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, V, mul_apply, Fin.sum_univ_three, vecMul_diagonal] <;> ring
  have sR : RightStochastic R := ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [R],
    fun i => by fin_cases i <;> norm_num [R, Fin.sum_univ_three]⟩
  have s1 : RightStochastic (1 : Matrix (Fin 3) (Fin 3) ℝ) := ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp,
    fun i => by fin_cases i <;> simp [one_apply]⟩
  have key := h 3 (by decide) R 1 2 1 sR s1 two_pos one_pos ![(0, 0), (0, 1), (2, 2)] (by decide)
  rw [show transition (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 = 1 by simp [transition], hP] at key
  simp only [selectedMatrix, det_fin_three, one_apply] at key
  norm_num at key
  have ha : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hb : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  have h1 := Real.exp_pos (-1)
  have h2 := Real.exp_pos (-2)
  have h3 := le_abs_self (2 * Real.exp (-1) - 2 * Real.exp (-2))
  nlinarith [mul_pos h2 (mul_pos h1 (sub_pos.mpr ha))]
