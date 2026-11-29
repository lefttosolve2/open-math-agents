import OMAStatements.S_wp_simple_continued_fraction
import Mathlib

/-!
Induction gives `convergent n = p/q` with `p, q > 0` and `p² - 2q² = ±1`. Then
`|p/q - √2| (p/q + √2) = |p² - 2q²| / q² = 1/q²` and `p/q + √2 > 1`.
-/

open OMA.S_wp_simple_continued_fraction in
theorem OMA.solution : type_of% @OMA.S_wp_simple_continued_fraction.main := by
  have key : ∀ n : ℕ, 0 < (pair n).1 ∧ 0 < (pair n).2 ∧
      convergent n = ((pair n).1 : ℝ) / ((pair n).2 : ℝ) ∧
      (pair n).1 ^ 2 - 2 * (pair n).2 ^ 2 = (-1 : ℤ) ^ (n + 1) := by
    intro n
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
      have e1 : (pair (n + 1)).1 = (pair n).1 + 2 * (pair n).2 := rfl
      have e2 : (pair (n + 1)).2 = (pair n).1 + (pair n).2 := rfl
      have e3 : convergent (n + 1) = 1 + 1 / (convergent n + 1) := rfl
      have hpR : (0 : ℝ) < ((pair n).1 : ℝ) := by exact_mod_cast hp
      have hqR : (0 : ℝ) < ((pair n).2 : ℝ) := by exact_mod_cast hq
      have hq0 : ((pair n).2 : ℝ) ≠ 0 := hqR.ne'
      have hpq : ((pair n).1 : ℝ) + ((pair n).2 : ℝ) ≠ 0 := ne_of_gt (by linarith)
      rw [e1, e2, e3, hc]
      refine ⟨by linarith, by linarith, ?_, ?_⟩
      · push_cast
        rw [div_add_one hq0, one_div, inv_div, eq_div_iff hpq, add_mul, div_mul_cancel₀ _ hpq]
        ring
      · rw [pow_succ]
        linear_combination (-1 : ℤ) * he
  intro n
  obtain ⟨hp, hq, hc, he⟩ := key n
  show 0 < (pair n).1 ∧ 0 < (pair n).2 ∧ convergent n = ((pair n).1 : ℝ) / ((pair n).2 : ℝ) ∧
    (pair n).1 ^ 2 - 2 * (pair n).2 ^ 2 = (-1 : ℤ) ^ (n + 1) ∧
    |convergent n - Real.sqrt 2| < 1 / ((pair n).2 : ℝ) ^ 2
  refine ⟨hp, hq, hc, he, ?_⟩
  have hpR : (0 : ℝ) < ((pair n).1 : ℝ) := by exact_mod_cast hp
  have hqR : (0 : ℝ) < ((pair n).2 : ℝ) := by exact_mod_cast hq
  have heR : ((pair n).1 : ℝ) ^ 2 - 2 * ((pair n).2 : ℝ) ^ 2 = (-1) ^ (n + 1) := by
    exact_mod_cast he
  have habs : |((pair n).1 : ℝ) ^ 2 - 2 * ((pair n).2 : ℝ) ^ 2| = 1 := by
    rw [heR, abs_pow, abs_neg, abs_one, one_pow]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 2 := by
    have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
    rwa [Real.sqrt_one] at this
  rw [hc]
  generalize Real.sqrt 2 = s at hs2 hs1 ⊢
  generalize ((pair n).1 : ℝ) = P at hpR habs ⊢
  generalize ((pair n).2 : ℝ) = Q at hqR habs ⊢
  have hq2 : Q ^ 2 ≠ 0 := pow_ne_zero 2 hqR.ne'
  have hpos : 0 < P / Q + s := add_pos (div_pos hpR hqR) (by linarith)
  have h1 : (P / Q - s) * (P / Q + s) = (P ^ 2 - 2 * Q ^ 2) / Q ^ 2 := by
    have : (P / Q - s) * (P / Q + s) = (P / Q) ^ 2 - s ^ 2 := by ring
    rw [this, hs2, div_pow, eq_div_iff hq2, sub_mul, div_mul_cancel₀ _ hq2]
  have hprod : |P / Q - s| * (P / Q + s) = 1 / Q ^ 2 := by
    calc |P / Q - s| * (P / Q + s) = |P / Q - s| * |P / Q + s| := by rw [abs_of_pos hpos]
      _ = |(P / Q - s) * (P / Q + s)| := (abs_mul _ _).symm
      _ = 1 / Q ^ 2 := by rw [h1, abs_div, habs, abs_of_pos (pow_pos hqR 2)]
  have hpos2 : 0 < 1 / Q ^ 2 := one_div_pos.mpr (pow_pos hqR 2)
  have hd : 0 < |P / Q - s| := by
    rcases (abs_nonneg (P / Q - s)).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hprod
      linarith
  have hgt : 0 < |P / Q - s| * (P / Q + s - 1) :=
    mul_pos hd (by linarith [div_pos hpR hqR])
  calc |P / Q - s| < |P / Q - s| * (P / Q + s) := by nlinarith [hgt]
    _ = 1 / Q ^ 2 := hprod
