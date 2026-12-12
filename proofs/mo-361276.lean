import OMAStatements.S_mo_361276
import Mathlib

open Real

namespace OMA.P_mo_361276

noncomputable def d (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => r * d r k + 1

lemma d_pos {r : ℝ} (hr : 0 < r) : ∀ k, 0 < d r k
  | 0 => one_pos
  | k + 1 => by have := d_pos hr k; simp only [d]; positivity

lemma iter {a r : ℝ} (ha : 0 < a) (k : ℕ) (x : ℝ) (hx : 0 < x) :
    (fun y : ℝ => (y / a) ^ r)^[k] x = x ^ (r ^ k) * a ^ (1 - d r k) := by
  induction k with
  | zero => simp [d]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, div_eq_mul_inv, mul_assoc, ← rpow_neg_one a,
      ← rpow_add ha, mul_rpow (by positivity) (by positivity), ← rpow_mul hx.le, ← rpow_mul ha.le]
    simp only [d, pow_succ]
    congr 2
    ring

end OMA.P_mo_361276

open OMA.P_mo_361276 in
theorem OMA.solution : type_of% @OMA.S_mo_361276.main := by
  intro n hn
  obtain ⟨b, ⟨hb1, hb2⟩, hb⟩ := intermediate_value_Icc (show (1:ℝ) ≤ 2 by norm_num)
    (show ContinuousOn (fun b : ℝ => b ^ (n + 1) - b ^ n - 1) _ by fun_prop)
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨by simp,
      by simp only [pow_succ]; linarith [one_le_pow₀ (n := n) (a := (2:ℝ)) (by norm_num)]⟩)
  simp only at hb
  have hbpos : 0 < b := by linarith
  have hD := d_pos (one_div_pos.2 hbpos) n
  set a : ℝ := b ^ (-(1 / d (1 / b) n)) with ha
  have hapos : 0 < a := rpow_pos_of_pos hbpos _
  have haD : a ^ d (1 / b) n = 1 / b := by
    rw [ha, ← rpow_mul hbpos.le, neg_mul, one_div_mul_cancel hD.ne', rpow_neg_one, one_div]
  refine ⟨a, b, hapos, hbpos, hb, fun x hx => ?_, fun y hy => ?_, fun x hx => ?_⟩
  · rw [mul_div_cancel_left₀ _ hapos.ne', one_div, rpow_rpow_inv hx.le hbpos.ne']
  · rw [one_div, rpow_inv_rpow (div_pos hy hapos).le hbpos.ne']
    field_simp
  · refine ((hasDerivAt_rpow_const (p := b) (Or.inl hx.ne')).const_mul a).congr_deriv ?_
    rw [iter hapos n x hx]
    have hexp : b - 1 = (1 / b) ^ n := by
      rw [one_div_pow, eq_div_iff (pow_pos hbpos n).ne']
      linear_combination hb
    have hconst : a ^ (1 - d (1 / b) n) = a * b := by
      rw [rpow_sub hapos, rpow_one, haD]
      field_simp
    rw [← hexp, hconst]
    ring
