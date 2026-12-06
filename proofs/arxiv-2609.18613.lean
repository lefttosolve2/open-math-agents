import OMAStatements.S_arxiv_2609_18613
import Mathlib

theorem OMA.key (p q : ℝ) (hp : 40 ≤ p) (hq : 40 * p ≤ q) :
    (9/10 : ℝ) * (p * q ^ 2) ≤ (q - p) * (p - 1) * (q - 1) := by
  have h1 : (39/40 : ℝ) * q ≤ q - p := by linarith
  have h2 : (39/40 : ℝ) * p ≤ p - 1 := by linarith
  have h3 : (39/40 : ℝ) * q ≤ q - 1 := by nlinarith
  have hq0 : 0 ≤ q := by nlinarith
  have hp0 : 0 ≤ p := by linarith
  have h12 : ((39/40 : ℝ) * q) * ((39/40) * p) ≤ (q - p) * (p - 1) :=
    mul_le_mul h1 h2 (by positivity) (by linarith)
  have h123 : ((39/40 : ℝ) * q) * ((39/40) * p) * ((39/40) * q) ≤ (q - p) * (p - 1) * (q - 1) :=
    mul_le_mul h12 h3 (by positivity) (by nlinarith)
  have : (9/10 : ℝ) * (p * q ^ 2) ≤ ((39/40 : ℝ) * q) * ((39/40) * p) * ((39/40) * q) := by
    have : 0 ≤ p * q ^ 2 := by positivity
    nlinarith
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_18613.main := by
  intro β₁ β₂ h1 h12
  set b1 := β₁ - 1 with hb1
  set b2 := β₂ - 1 with hb2
  have hb1p : 0 < b1 := by rw [hb1]; linarith
  have hd : 0 < b2 - b1 := by rw [hb1, hb2]; linarith
  refine ⟨max 1 (max ((40:ℝ) ^ (1 / b1)) ((40:ℝ) ^ (1 / (b2 - b1)))), le_max_left _ _, ?_⟩
  intro N hN a ha
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN0 : 0 < N := by linarith
  have hA : (40:ℝ) ^ (1 / b1) ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hB : (40:ℝ) ^ (1 / (b2 - b1)) ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hp : 40 ≤ N ^ b1 := by
    have := Real.rpow_le_rpow (by positivity) hA hb1p.le
    rwa [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hb1p.ne', Real.rpow_one] at this
  have hr : 40 ≤ N ^ (b2 - b1) := by
    have := Real.rpow_le_rpow (by positivity) hB hd.le
    rwa [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hd.ne', Real.rpow_one] at this
  have hq : N ^ b2 = N ^ b1 * N ^ (b2 - b1) := by
    rw [← Real.rpow_add hN0]; ring_nf
  have hq' : 40 * N ^ b1 ≤ N ^ b2 := by
    rw [hq]; nlinarith
  have e1 : ∀ b : ℝ, (N * a) ^ b = N ^ b * a ^ b := fun b => Real.mul_rpow hN0.le ha.le
  have e2 : ∀ b : ℝ, (N * N * a) ^ b = N ^ b * N ^ b * a ^ b := fun b => by
    rw [Real.mul_rpow (by positivity) ha.le, Real.mul_rpow hN0.le hN0.le]
  have hdet : (OMA.S_arxiv_2609_18613.linearization β₁ β₂ a (N * a) (N * N * a)).det
      = β₁ * β₂ * a ^ b1 * a ^ b2 * ((N ^ b2 - N ^ b1) * (N ^ b1 - 1) * (N ^ b2 - 1)) := by
    simp only [OMA.S_arxiv_2609_18613.linearization, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
    rw [← hb1, ← hb2, e1, e1, e2, e2]
    simp only [Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_zero, Matrix.cons_val_one,
      Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_succ]
    ring
  rw [hdet, e1, e2]
  have hk := OMA.key (N ^ b1) (N ^ b2) hp hq'
  have hpos : 0 < β₁ * β₂ * a ^ b1 * a ^ b2 := by
    have : 0 < β₂ := by linarith
    have : 0 < β₁ := by linarith
    positivity
  have := mul_le_mul_of_nonneg_left hk hpos.le
  nlinarith [this]
