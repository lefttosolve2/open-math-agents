import OMAStatements.S_arxiv_2306_12308
import Mathlib

/-!
Write `s = sqrt t`, so that the claim is `2 s² log s - s² + 1 ≤ 9 M² (s - 1)²`. Three ranges:
* `s ≤ 4`: from `log s ≤ s - 1` the left side is at most `(s - 1)² (2 s + 1) ≤ 9 (s - 1)²`;
* `4 ≤ s ≤ 18`: `log s ≤ 3` because `18 ≤ e³`, so the left side is at most `5 s² + 1`, which is
  at most `9 (s - 1)²` since `(s - 4) (4 s - 2) ≥ 0`;
* `s ≥ 18`: the hypothesis gives `2 log s ≤ 8 M²`, so the left side is at most
  `(8 M² - 1) s² + 1`, and `9 M² (s - 1)² - (8 M² - 1) s² - 1 = (M² + 1) s (s - 18) + 18 s + 9 M² - 1`.
The case `t = 0` is immediate.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_12308.main := by
  intro M t hM ht hte
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  rcases eq_or_lt_of_le ht with h0 | hpos
  · subst h0
    rw [Real.sqrt_zero]
    nlinarith
  · obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt t := ⟨_, rfl⟩
    have hs0 : 0 < s := by
      rw [hs]
      exact Real.sqrt_pos.mpr hpos
    have hst : s ^ 2 = t := by
      rw [hs]
      exact Real.sq_sqrt hpos.le
    have hlog : Real.log t = 2 * Real.log s := by
      rw [hs, Real.log_sqrt hpos.le]
      ring
    have hl2 : 2 * Real.log s ≤ 8 * M ^ 2 := by
      rw [← hlog]
      exact (Real.log_le_iff_le_exp hpos).mpr hte
    have hle : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs0
    rw [← hs, hlog, ← hst]
    rcases le_total s 4 with h4 | h4
    · nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hle),
        mul_nonneg (sq_nonneg (s - 1)) (sub_nonneg.mpr h4),
        mul_nonneg (sq_nonneg (s - 1)) (sub_nonneg.mpr hM2)]
    · rcases le_total s 18 with h18 | h18
      · have he3 : (18 : ℝ) ≤ Real.exp 3 := by
          have h1 := Real.exp_one_gt_d9
          have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by
            rw [← Real.exp_nat_mul]
            norm_num
          have h3 : (18 : ℝ) ≤ (2.7 : ℝ) ^ 3 := by norm_num
          have h5 : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 :=
            pow_le_pow_left₀ (by norm_num) (by linarith) 3
          rw [h2]
          linarith
        have hl3 : Real.log s ≤ 3 := by
          rw [Real.log_le_iff_le_exp hs0]
          linarith
        nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hl3),
          mul_nonneg (sub_nonneg.mpr h4) (by linarith : (0 : ℝ) ≤ 4 * s - 2),
          mul_nonneg (sq_nonneg (s - 1)) (sub_nonneg.mpr hM2)]
      · nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hl2),
          mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ M ^ 2 + 1) hs0.le)
            (sub_nonneg.mpr h18)]
