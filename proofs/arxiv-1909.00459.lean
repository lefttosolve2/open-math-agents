import OMAStatements.S_arxiv_1909_00459
import Mathlib

/-!
# Counterexample to the displayed near-subadditivity bound in arXiv:1909.00459

We disprove `OMA.S_arxiv_1909_00459.main`, which asserts that for all `p > 0` and `x, y ≥ 0`,
`f p (x + y) ≤ 2 * (1 + (Real.log 2) ^ p) * (f p x + f p y)` where
`f p x = (1 + Real.posLog x ^ p) * x`.

The displayed inequality omits the `2 ^ (p - 1)` factor from `(a + b)^p ≤ 2^(p-1)(a^p + b^p)`.
At the non-degenerate witness `p = 10`, `x = 2`, `y = 2`:
- Since `3 / 5 < Real.log 2 < 4 / 5`, we have `Real.posLog 4 = 2 * Real.log 2 > 6 / 5`, so
  `f 10 (2 + 2) > (1 + (6 / 5) ^ 10) * 4 > 28`.
- Meanwhile `Real.log 2 ^ 10 < (4 / 5) ^ 10 < 1 / 8`, so
  `2 * (1 + Real.log 2 ^ 10) * (f 10 2 + f 10 2) < 2 * (9 / 8) * (9 / 2) = 81 / 8 < 28`.
-/

namespace OMA.S_arxiv_1909_00459

private lemma log_two_bounds : 3 / 5 < Real.log 2 ∧ Real.log 2 < 4 / 5 := by
  constructor
  · have hneg := Real.add_one_le_exp (-(1 / 5 : ℝ))
    rw [Real.exp_neg] at hneg
    have hexp_pos : 0 < Real.exp (1 / 5 : ℝ) := Real.exp_pos _
    have hexp1 : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by
      rw [inv_eq_one_div, le_div_iff₀ hexp_pos] at hneg
      linarith
    have hexp3 : Real.exp (3 / 5 : ℝ) < 2 := by
      have hmul : Real.exp (3 / 5 : ℝ) = Real.exp (1 / 5 : ℝ) ^ 3 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [hmul]
      have hle : Real.exp (1 / 5 : ℝ) ^ 3 ≤ (5 / 4 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (le_of_lt hexp_pos) hexp1 3
      linarith [show (5 / 4 : ℝ) ^ 3 < 2 by norm_num]
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp3
  · have hpos := Real.add_one_le_exp (1 / 5 : ℝ)
    have hexp4 : (2 : ℝ) < Real.exp (4 / 5 : ℝ) := by
      have hmul : Real.exp (4 / 5 : ℝ) = Real.exp (1 / 5 : ℝ) ^ 4 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [hmul]
      have hle : (6 / 5 : ℝ) ^ 4 ≤ Real.exp (1 / 5 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 4
      linarith [show (2 : ℝ) < (6 / 5 : ℝ) ^ 4 by norm_num]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp4

lemma disproof_proof :
    ¬ (∀ p : ℝ, 0 < p → ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
        f p (x + y) ≤ 2 * (1 + Real.log 2 ^ p) * (f p x + f p y)) := by
  intro h
  have hspec := h 10 (by norm_num) 2 2 (by norm_num) (by norm_num)
  obtain ⟨hlog_lb, hlog_ub⟩ := log_two_bounds
  have hlog_pos : 0 ≤ Real.log 2 := by linarith
  have hpos2 : Real.posLog 2 = Real.log 2 := max_eq_right hlog_pos
  have hpos4 : Real.posLog (2 + 2) = 2 * Real.log 2 := by
    have h4 : (2 + 2 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.posLog, Real.log_pow, Nat.cast_ofNat, max_eq_right (by linarith)]
  have hlhs_gt : (28 : ℝ) < f 10 (2 + 2) := by
    unfold f
    rw [hpos4]
    have hrpow : (2 * Real.log 2) ^ (10 : ℝ) = (2 * Real.log 2) ^ (10 : ℕ) :=
      Real.rpow_natCast _ 10
    rw [hrpow]
    have hpow_ge : (6 / 5 : ℝ) ^ 10 ≤ (2 * Real.log 2) ^ 10 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 10
    have hnum : (6 : ℝ) < (6 / 5 : ℝ) ^ 10 := by norm_num
    nlinarith
  have hrhs_lt : 2 * (1 + Real.log 2 ^ (10 : ℝ)) * (f 10 2 + f 10 2) < 11 := by
    unfold f
    rw [hpos2, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hpow_lt : Real.log 2 ^ 10 ≤ (4 / 5 : ℝ) ^ 10 :=
      pow_le_pow_left₀ hlog_pos (le_of_lt hlog_ub) 10
    have hnum : (4 / 5 : ℝ) ^ 10 < 1 / 8 := by norm_num
    have hlt18 : Real.log 2 ^ 10 < 1 / 8 := lt_of_le_of_lt hpow_lt hnum
    have h1 : 1 + Real.log 2 ^ 10 < 9 / 8 := by linarith
    have h2 : 0 ≤ 1 + Real.log 2 ^ 10 := by positivity
    nlinarith
  linarith

end OMA.S_arxiv_1909_00459

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1909_00459.main) :=
  OMA.S_arxiv_1909_00459.disproof_proof
