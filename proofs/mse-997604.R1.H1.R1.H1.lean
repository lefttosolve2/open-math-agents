import OMAReductions.R_mse_997604_R1_H1_R1

/-!
# MSE 997604, step `R1.H1.R1.H1`: the comparison term is monotone above two.

For `2 ≤ a ≤ b` we show `a/4 - a/(160 log a) ≤ b/4 - b/(160 log b)`. Writing `u = log a`,
`w = log b`, the inequality is `(a - b)/4 ≤ (a w - b u)/(160 u w)`, i.e.
`40 u w (a - b) ≤ a w - b u`. Since `a ≤ b`, the left side is at most `u (a - b)` provided
`40 w ≥ 1`, which holds because `w ≥ log 2 > 1/2`. And `a w - b u = u (a - b) + a (w - u)`, which
is at least `u (a - b)` because `w ≥ u` and `a ≥ 0`. This is the monotonicity the parent step needs
to reduce the real-variable lower bound to checks at primes.
-/

theorem OMA.solution : OMA.R_mse_997604_R1_H1_R1.H1 := by
  intro a b ha2 hab
  have ha0 : (0 : ℝ) < a := by linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hla : (1 / 2 : ℝ) ≤ Real.log a := le_trans hlog2 (Real.log_le_log (by norm_num) ha2)
  have hlb : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) hab
  have hlb2 : (1 / 2 : ℝ) ≤ Real.log b := le_trans hla hlb
  have hua : 0 < Real.log a := by linarith
  have hub : 0 < Real.log b := by linarith
  have key : Real.log a * (a - b) ≤ a * Real.log b - b * Real.log a := by
    have h : 0 ≤ a * (Real.log b - Real.log a) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have key2 : 40 * Real.log a * Real.log b * (a - b) ≤ Real.log a * (a - b) := by
    have hd : a - b ≤ 0 := by linarith
    have h1 : Real.log a * (a - b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hua.le hd
    have h2 : (0 : ℝ) ≤ 40 * Real.log b - 1 := by linarith
    have h3 : Real.log a * (a - b) * (40 * Real.log b - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h1 h2
    nlinarith [h3]
  have hnum : 40 * Real.log a * Real.log b * (a - b) ≤ a * Real.log b - b * Real.log a :=
    le_trans key2 key
  have hden : (0 : ℝ) < 160 * Real.log a * Real.log b := by positivity
  have hdiv : a / (160 * Real.log a) - b / (160 * Real.log b) =
      (a * Real.log b - b * Real.log a) / (160 * Real.log a * Real.log b) := by
    field_simp
  have hhalf : (a - b) / 4 ≤
      (a * Real.log b - b * Real.log a) / (160 * Real.log a * Real.log b) := by
    rw [div_le_div_iff₀ (by norm_num) hden]
    nlinarith [hnum]
  have hquart : a / 4 - b / 4 = (a - b) / 4 := by ring
  linarith
