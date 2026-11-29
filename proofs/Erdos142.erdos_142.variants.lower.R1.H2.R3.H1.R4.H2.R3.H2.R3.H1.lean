import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R3
import Mathlib

/-!
# A lower bound for `N` from the exponential hypothesis (step `H1`)

If `1 ≤ B`, `1 ≤ x` and `exp (max A 4 * x ^ B) ≤ N`, then `50 ≤ N`: the exponent is at least `4`, and
`exp 4 = (exp 1) ^ 4 > 2.7 ^ 4 > 50`.
-/

namespace E142Exp50

lemma base (A B x t : ℝ) (N : ℕ) (hB : 1 ≤ B) (hx : 1 ≤ x) (ht : 0 ≤ t)
    (h : Real.exp (max A t * x ^ B) ≤ (N : ℝ)) : Real.exp t ≤ (N : ℝ) := by
  have hx1 : (1 : ℝ) ≤ x ^ B := Real.one_le_rpow hx (by linarith)
  have hmax : t ≤ max A t := le_max_right _ _
  have h4 : t ≤ max A t * x ^ B := by
    calc t = t * 1 := (mul_one t).symm
      _ ≤ max A t * x ^ B := mul_le_mul hmax hx1 zero_le_one (le_trans ht hmax)
  exact le_trans (Real.exp_le_exp.mpr h4) h

lemma exp_one_gt : (2.7 : ℝ) < Real.exp 1 := by
  have h := Real.exp_one_gt_d9
  linarith

lemma exp_gt : (50 : ℝ) < Real.exp 4 := by
  have e : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [e]
  have h := exp_one_gt
  calc (50 : ℝ) < 2.7 ^ 4 := by norm_num
    _ < Real.exp 1 ^ 4 := by gcongr

theorem h1_main : ∀ (A B x : ℝ) (N : ℕ), 1 ≤ A → 1 ≤ B → 1 ≤ x →
    Real.exp (max A 4 * x ^ B) ≤ (N : ℝ) → 50 ≤ N := by
  intro A B x N _ hB hx h
  have he := base A B x 4 N hB hx (by norm_num) h
  have hlt : (50 : ℝ) < (N : ℝ) := lt_of_lt_of_le exp_gt he
  exact_mod_cast hlt.le

end E142Exp50

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R3.H1 :=
  E142Exp50.h1_main
