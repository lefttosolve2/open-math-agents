import OMAStatements.S_arxiv_1809_06451
import Mathlib

/-!
For `k ≥ q ≥ 3` the function is `(q - 1) k² / (q (k² - 2k + q - 1))`, with positive denominator
`(k - 1)² + q - 2`. For `q ≤ a < b` the difference of the cross products is
`q (q - 1) (b - a) (2ab - (q - 1)(a + b)) > 0`. The value at `k = q` is `q (q - 1) / (q² - q - 1)`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_06451.main := by
  intro q hq
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have key : ∀ k : ℝ, (q : ℝ) ≤ k →
      OMA.S_arxiv_1809_06451.target q k = ((q : ℝ) - 1) * k ^ 2 / (q * (k ^ 2 - 2 * k + q - 1)) := by
    intro k hk
    have hk0 : k ≠ 0 := by linarith
    have hq0 : (q : ℝ) ≠ 0 := by linarith
    have hD : k ^ 2 - 2 * k + q - 1 ≠ 0 := by nlinarith [sq_nonneg (k - 1)]
    have hD' : k - (k - q + 1) / k - 1 ≠ 0 := by
      have e : k - (k - q + 1) / k - 1 = (k ^ 2 - 2 * k + q - 1) / k := by
        field_simp
        ring
      rw [e]
      exact div_ne_zero hD hk0
    unfold OMA.S_arxiv_1809_06451.target
    rw [div_eq_div_iff hD' (mul_ne_zero hq0 hD)]
    field_simp
    ring
  constructor
  · intro a ha b hb hab
    have ha' : (q : ℝ) ≤ a := ha
    have hb' : (q : ℝ) ≤ b := hb
    rw [key a ha', key b hb']
    have hDa : 0 < (q : ℝ) * (a ^ 2 - 2 * a + q - 1) := by
      have : 0 < a ^ 2 - 2 * a + q - 1 := by nlinarith [sq_nonneg (a - 1)]
      exact mul_pos (by linarith) this
    have hDb : 0 < (q : ℝ) * (b ^ 2 - 2 * b + q - 1) := by
      have : 0 < b ^ 2 - 2 * b + q - 1 := by nlinarith [sq_nonneg (b - 1)]
      exact mul_pos (by linarith) this
    rw [div_lt_div_iff₀ hDb hDa]
    have h1 : 0 < (q : ℝ) * ((q : ℝ) - 1) := mul_pos (by linarith) (by linarith)
    have hp : 0 < 2 * a * b - ((q : ℝ) - 1) * (a + b) := by
      nlinarith [mul_pos (show 0 < b by linarith) (show 0 < a - ((q : ℝ) - 1) by linarith),
        mul_pos (show 0 < a by linarith) (show 0 < b - ((q : ℝ) - 1) by linarith)]
    have h2 : b ^ 2 * (a ^ 2 - 2 * a + q - 1) < a ^ 2 * (b ^ 2 - 2 * b + q - 1) := by
      nlinarith [mul_pos (sub_pos.2 hab) hp]
    nlinarith [mul_lt_mul_of_pos_left h2 h1]
  · rw [key q le_rfl]
    have hq0 : (q : ℝ) ≠ 0 := by linarith
    have hne : (q : ℝ) ^ 2 - q - 1 ≠ 0 := by nlinarith
    have e : (q : ℝ) ^ 2 - 2 * q + q - 1 = (q : ℝ) ^ 2 - q - 1 := by ring
    have e2 : (1 : ℝ) + 1 / ((q : ℝ) ^ 2 - q - 1) = ((q : ℝ) ^ 2 - q) / ((q : ℝ) ^ 2 - q - 1) := by
      rw [eq_div_iff hne, add_mul, one_mul, one_div, inv_mul_cancel₀ hne]
      ring
    rw [e, e2, div_eq_div_iff (mul_ne_zero hq0 hne) hne]
    ring
