import OMAStatements.S_wp_simple_continued_fraction

/-!
Write `p_n / q_n` for the pair. By induction `p_n, q_n > 0`, the convergent is `p_n / q_n`
(because `1 + 1 / (p / q + 1) = (p + 2 q) / (p + q)`) and
`p_{n+1}² - 2 q_{n+1}² = -(p_n² - 2 q_n²)`, so `p_n² - 2 q_n² = (-1)^(n+1)`.

Then `|p - q √2| (p + q √2) = |p² - 2 q²| = 1`, hence
`|p / q - √2| = 1 / (q (p + q √2)) < 1 / q²`, since `p + q √2 > q`.
-/

namespace WPSimpleCF

open OMA.S_wp_simple_continued_fraction

theorem aux (n : ℕ) : 0 < (pair n).1 ∧ 0 < (pair n).2 ∧
    convergent n = ((pair n).1 : ℝ) / ((pair n).2 : ℝ) ∧
    (pair n).1 ^ 2 - 2 * (pair n).2 ^ 2 = (-1 : ℤ) ^ (n + 1) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (0 : ℤ) < 1
      norm_num
    · show (0 : ℤ) < 1
      norm_num
    · show (1 : ℝ) = ((1 : ℤ) : ℝ) / ((1 : ℤ) : ℝ)
      norm_num
    · show (1 : ℤ) ^ 2 - 2 * 1 ^ 2 = (-1) ^ (0 + 1)
      norm_num
  | succ n ih =>
    obtain ⟨hp, hq, hc, he⟩ := ih
    have hp' : (0 : ℝ) < ((pair n).1 : ℝ) := by exact_mod_cast hp
    have hq' : (0 : ℝ) < ((pair n).2 : ℝ) := by exact_mod_cast hq
    refine ⟨?_, ?_, ?_, ?_⟩
    · show 0 < (pair n).1 + 2 * (pair n).2
      linarith
    · show 0 < (pair n).1 + (pair n).2
      linarith
    · show 1 + 1 / (convergent n + 1)
        = (((pair n).1 + 2 * (pair n).2 : ℤ) : ℝ) / (((pair n).1 + (pair n).2 : ℤ) : ℝ)
      rw [hc]
      push_cast
      field_simp
      ring
    · show ((pair n).1 + 2 * (pair n).2) ^ 2 - 2 * ((pair n).1 + (pair n).2) ^ 2
        = (-1) ^ (n + 1 + 1)
      rw [pow_succ (-1 : ℤ) (n + 1), ← he]
      ring

end WPSimpleCF

open OMA.S_wp_simple_continued_fraction in
theorem OMA.solution : type_of% @OMA.S_wp_simple_continued_fraction.main := by
  intro n p q
  obtain ⟨hp, hq, hc, he⟩ := WPSimpleCF.aux n
  have hp' : (0 : ℝ) < ((pair n).1 : ℝ) := by exact_mod_cast hp
  have hq' : (0 : ℝ) < ((pair n).2 : ℝ) := by exact_mod_cast hq
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have heR : ((pair n).1 : ℝ) ^ 2 - 2 * ((pair n).2 : ℝ) ^ 2 = (-1 : ℝ) ^ (n + 1) := by
    exact_mod_cast he
  have hpos : 0 < ((pair n).1 : ℝ) + (pair n).2 * Real.sqrt 2 := by positivity
  have hprod : (((pair n).1 : ℝ) - (pair n).2 * Real.sqrt 2)
      * ((pair n).1 + (pair n).2 * Real.sqrt 2) = (-1 : ℝ) ^ (n + 1) := by
    linear_combination heR - ((pair n).2 : ℝ) ^ 2 * hs2
  have habs : |((pair n).1 : ℝ) - (pair n).2 * Real.sqrt 2|
      * ((pair n).1 + (pair n).2 * Real.sqrt 2) = 1 := by
    have h1 := congrArg (fun x : ℝ => |x|) hprod
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow] at h1
    rw [abs_of_pos hpos] at h1
    exact h1
  have hX : |((pair n).1 : ℝ) - (pair n).2 * Real.sqrt 2|
      = 1 / ((pair n).1 + (pair n).2 * Real.sqrt 2) := eq_div_of_mul_eq hpos.ne' habs
  have hfinal : |convergent n - Real.sqrt 2| < 1 / ((pair n).2 : ℝ) ^ 2 := by
    have h1 : ((pair n).1 : ℝ) / (pair n).2 - Real.sqrt 2
        = (((pair n).1 : ℝ) - (pair n).2 * Real.sqrt 2) / (pair n).2 := by
      field_simp
    rw [hc, h1, abs_div, abs_of_pos hq', hX, div_div,
      one_div_lt_one_div (by positivity) (by positivity)]
    nlinarith [mul_pos hp' hq', mul_pos (mul_pos hq' hq') (sub_pos.mpr hs1)]
  exact ⟨hp, hq, hc, he, hfinal⟩
