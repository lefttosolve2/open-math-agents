import OMAStatements.S_arxiv_2609_18613
import Mathlib

namespace OMA.S_arxiv_2609_18613

lemma poly_ineq (A B : ℝ) (hA : 40 ≤ A) (hB : 40 * A ≤ B) :
    (9 / 10) * (A * B ^ 2) ≤ A * B ^ 2 - A ^ 2 * B - B ^ 2 + A ^ 2 + B - A := by
  have hB1 : 1 ≤ B := by linarith
  have hA0 : 0 ≤ A := by linarith
  have h1 : 40 * (A ^ 2 * B) ≤ A * B ^ 2 := by
    have := mul_le_mul_of_nonneg_right hB (mul_nonneg hA0 (by linarith : (0:ℝ) ≤ B))
    nlinarith
  have h2 : 40 * B ^ 2 ≤ A * B ^ 2 := mul_le_mul_of_nonneg_right hA (sq_nonneg B)
  have h3 : A ^ 2 ≤ A ^ 2 * B := by
    have := mul_le_mul_of_nonneg_left hB1 (sq_nonneg A)
    linarith
  have hB2 : 40 ≤ B ^ 2 := by nlinarith
  have h4 : 40 * A ≤ A * B ^ 2 := by
    have := mul_le_mul_of_nonneg_left hB2 hA0
    linarith
  nlinarith

end OMA.S_arxiv_2609_18613

open OMA.S_arxiv_2609_18613 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_18613.main := by
  intro β₁ β₂ h1 h12
  set p := β₁ - 1 with hp
  set q := β₂ - 1 with hq
  have hp0 : 0 < p := by linarith
  have hqp : 0 < q - p := by linarith
  refine ⟨max 1 (max ((40 : ℝ) ^ (1 / p)) ((40 : ℝ) ^ (1 / (q - p)))), le_max_left _ _, ?_⟩
  intro N hN a ha
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN0 : 0 < N := by linarith
  have hNp : (40 : ℝ) ^ (1 / p) ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNq : (40 : ℝ) ^ (1 / (q - p)) ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  set A := N ^ p with hA
  set B := N ^ q with hB
  have hA40 : 40 ≤ A := by
    have := Real.rpow_le_rpow (by positivity) hNp hp0.le
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hp0.ne', Real.rpow_one] at this
  have hBA : 40 * A ≤ B := by
    have := Real.rpow_le_rpow (by positivity) hNq hqp.le
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hqp.ne', Real.rpow_one] at this
    have hBe : B = N ^ (q - p) * A := by
      rw [hB, hA, ← Real.rpow_add hN0]; ring_nf
    rw [hBe]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  set u := a ^ p
  set v := a ^ q
  have hu : 0 < u := Real.rpow_pos_of_pos ha p
  have hv : 0 < v := Real.rpow_pos_of_pos ha q
  have e1 : (N * a) ^ p = A * u := Real.mul_rpow hN0.le ha.le
  have e2 : (N * N * a) ^ p = A * A * u := by
    rw [Real.mul_rpow (by positivity) ha.le, Real.mul_rpow hN0.le hN0.le]
  have f1 : (N * a) ^ q = B * v := Real.mul_rpow hN0.le ha.le
  have f2 : (N * N * a) ^ q = B * B * v := by
    rw [Real.mul_rpow (by positivity) ha.le, Real.mul_rpow hN0.le hN0.le]
  rw [linearization, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have e0 : a ^ (β₁ - 1) = u := rfl
  have e0' : a ^ (β₂ - 1) = v := rfl
  rw [e0, e0', ← hp, ← hq, e1, e2, f1, f2]
  have hb : 0 < β₁ * β₂ * u * v := by
    have : 0 < β₁ := by linarith
    have : 0 < β₂ := by linarith
    positivity
  have key := poly_ineq A B hA40 hBA
  have := mul_le_mul_of_nonneg_left key hb.le
  nlinarith [this]
