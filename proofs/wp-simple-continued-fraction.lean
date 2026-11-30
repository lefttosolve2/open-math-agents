import OMAStatements.S_wp_simple_continued_fraction

/-!
# The convergents `[1; 2, …, 2]` of `√2`

By induction, `(p, q) ↦ (p + 2q, p + q)` keeps `p, q > 0`, matches the recursion
`c ↦ 1 + 1/(c + 1)` (since `1 + q/(p + q) = (p + 2q)/(p + q)`), and flips the sign of `p² - 2q²`,
starting from `1 - 2 = -1`. Then `|p/q - √2| = |p² - 2q²| / (q (p + q√2)) = 1 / (q (p + q√2))`,
which is `< 1/q²` because `p + q√2 > q`.
-/

-- Problem: Wikipedia, Simple continued fraction (convergents of √2)
-- Credit: @SulkBash

open OMA.S_wp_simple_continued_fraction

namespace WPSCF

lemma pos (n : ℕ) : 0 < (pair n).1 ∧ 0 < (pair n).2 := by
  induction n with
  | zero => simp [pair]
  | succ n ih => simp only [pair]; constructor <;> linarith [ih.1, ih.2]

lemma conv (n : ℕ) : convergent n = ((pair n).1 : ℝ) / ((pair n).2 : ℝ) := by
  induction n with
  | zero => simp [convergent, pair]
  | succ n ih =>
    have hp : (0 : ℝ) < (pair n).1 := by exact_mod_cast (pos n).1
    have hq : (0 : ℝ) < (pair n).2 := by exact_mod_cast (pos n).2
    simp only [convergent, pair, ih]
    push_cast
    field_simp
    ring

lemma pell (n : ℕ) : (pair n).1 ^ 2 - 2 * (pair n).2 ^ 2 = (-1 : ℤ) ^ (n + 1) := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    simp only [pair]
    rw [show (-1 : ℤ) ^ (n + 1 + 1) = -((-1) ^ (n + 1)) by ring, ← ih]
    ring

end WPSCF

open WPSCF in
theorem OMA.solution : type_of% @OMA.S_wp_simple_continued_fraction.main := by
  intro n
  simp only
  obtain ⟨hp, hq⟩ := pos n
  refine ⟨hp, hq, conv n, pell n, ?_⟩
  rw [conv n]
  have hp' : (0 : ℝ) < ((pair n).1 : ℝ) := by exact_mod_cast hp
  have hq' : (0 : ℝ) < ((pair n).2 : ℝ) := by exact_mod_cast hq
  set p : ℝ := ((pair n).1 : ℝ) with hpdef
  set q : ℝ := ((pair n).2 : ℝ) with hqdef
  have hpell : p ^ 2 - 2 * q ^ 2 = (-1 : ℝ) ^ (n + 1) := by
    have := pell n
    have h' : (((pair n).1 ^ 2 - 2 * (pair n).2 ^ 2 : ℤ) : ℝ) = (((-1 : ℤ) ^ (n + 1) : ℤ) : ℝ) := by
      rw [this]
    push_cast at h'
    exact h'
  have habs : |p ^ 2 - 2 * q ^ 2| = 1 := by
    rw [hpell, abs_pow, abs_neg, abs_one, one_pow]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hden : 0 < p + q * Real.sqrt 2 := by positivity
  have key : p / q - Real.sqrt 2 = (p ^ 2 - 2 * q ^ 2) / (q * (p + q * Real.sqrt 2)) := by
    field_simp
    linear_combination (-q ^ 2) * hs2
  rw [key, abs_div, habs, abs_of_pos (by positivity)]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith
