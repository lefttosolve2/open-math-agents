import OMAStatements.S_arxiv_2505_24387
import Mathlib

-- Problem: arxiv-2505.24387
-- Upstream: https://arxiv.org/abs/2505.24387
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_arxiv_2505_24387 in
lemma OMA.Aux2505.key (ρ c : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) (hc : 0 < c) (hc16 : c < 16) :
    Cond ρ c ↔ c * (1 + ρ) < 16 * ρ := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  constructor
  · intro h
    by_contra hn
    push Not at hn
    set x := ρ ^ 2 + c * (1 - ρ ^ 2) / 16 with hx
    have hxρ : ρ ≤ x := by nlinarith [mul_le_mul_of_nonneg_right hn h1ρ.le]
    have hx1 : ρ ^ 2 < x := by have : 0 < c * (1 - ρ ^ 2) := mul_pos hc h1ρ2; linarith
    have hx0 : 0 < x := by nlinarith
    have hxlt : x < 1 := by nlinarith [mul_pos h1ρ2 (by linarith : (0:ℝ) < 16 - c)]
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
    have h4 : Real.sqrt x ^ 4 = x ^ 2 := by
      rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, hsq]
    have hr1 : ρ < Real.sqrt x := by
      rw [Real.lt_sqrt h0.le]; exact hx1
    have hr2 : Real.sqrt x < 1 := by
      rw [Real.sqrt_lt' one_pos]; simpa using hxlt
    have := h _ hr1 hr2
    rw [hsq, h4, div_lt_div_iff₀ hx0 (by positivity)] at this
    have hg : c * x * (1 - ρ ^ 2) < 8 * ρ ^ 2 - 16 * ρ ^ 2 * x + 8 * x ^ 2 := by
      by_contra hn2
      push Not at hn2
      nlinarith [mul_le_mul_of_nonneg_right hn2 hx0.le]
    nlinarith
  · intro h r hr1 hr2
    have hr0 : 0 < r := by linarith
    have hB : 16 * ρ ^ 2 + c * (1 - ρ ^ 2) < 16 * ρ := by
      nlinarith [mul_lt_mul_of_pos_right h h1ρ]
    have hr2' : 0 < r ^ 2 := by positivity
    have key : c * r ^ 2 * (1 - ρ ^ 2) < 8 * ρ ^ 2 - 16 * ρ ^ 2 * r ^ 2 + 8 * r ^ 4 := by
      nlinarith [mul_lt_mul_of_pos_right hB hr2', sq_nonneg (r ^ 2 - ρ)]
    rw [div_lt_div_iff₀ hr2' (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right key hr2']

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_24387.main := by
  intro ρ h0 h1
  rw [OMA.Aux2505.key ρ 1 h0 h1 one_pos (by norm_num), OMA.Aux2505.key ρ 5 h0 h1 (by norm_num) (by norm_num)]
  constructor <;> constructor <;> intro h <;> linarith
