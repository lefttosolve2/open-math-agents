import OMAReductions.R_Green33_green_33_R1
import Mathlib

/-!
# Green 33: integer near-equality `k ||A|² - 2q| ≤ q` gives `| |A|/√q - √2 | < ε`

Given `k ≥ 1` and arbitrarily large `q` with a basis `A + A = ℤ/qℤ` and `k ||A|² - 2q| ≤ q`, put
`x = |A|/√q`.  Then `x² - 2 = (|A|² - 2q)/q`, so `|x² - 2| ≤ 1/k`, and since `x + √2 ≥ 1`,
`|x - √2| ≤ |x - √2|(x + √2) = |x² - 2| ≤ 1/k`.  Choosing `k` with `1/k < ε` gives the claim.
-/

open OMA.R_Green33_green_33_R1
open Filter
open scoped Pointwise

theorem OMA.solution : OMA.R_Green33_green_33_R1.H1 := by
  intro h ε hε
  rw [Filter.frequently_atTop]
  intro Q
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have h1e : (0 : ℝ) < 1 / ε := by positivity
  have hkR : (0 : ℝ) < (k : ℝ) := lt_trans h1e hk
  have hk0 : 0 < k := by exact_mod_cast hkR
  have hklt : 1 / (k : ℝ) < ε := by
    rw [div_lt_iff₀ hkR]
    have h2 : (1 / ε) * ε < (k : ℝ) * ε := by
      exact mul_lt_mul_of_pos_right hk hε
    have h2' : (1 : ℝ) < (k : ℝ) * ε := by
      rwa [one_div_mul_cancel (ne_of_gt hε)] at h2
    linarith [h2']
  obtain ⟨q, hQ, A, hbasis, hcore⟩ := h k hk0 Q
  refine ⟨q, hQ, A, hbasis, ?_⟩
  have hq : (0 : ℝ) < (q : ℝ) := by
    have : (0 : ℕ) < (q : ℕ) := q.pos
    exact_mod_cast this
  have hsq : Real.sqrt (q : ℝ) ≠ 0 := by positivity
  -- the integer near-equality, as a real inequality
  have h1 : (k : ℝ) * |((A.card : ℝ) ^ 2 - 2 * (q : ℝ))| ≤ (q : ℝ) := by
    have h' : ((k : ℤ) * |(A.card : ℤ) ^ 2 - 2 * ((q : ℕ) : ℤ)| : ℤ) ≤ (((q : ℕ) : ℤ) : ℤ) := hcore
    have h'' : ((k : ℤ) : ℝ) * |((A.card : ℤ) ^ 2 - 2 * ((q : ℕ) : ℤ) : ℤ)| ≤ (((q : ℕ) : ℤ) : ℝ) := by
      exact_mod_cast h'
    push_cast at h''
    exact h''
  -- `|x² - 2| ≤ 1/k`
  have hstep : |((A.card : ℝ) ^ 2 - 2 * (q : ℝ))| ≤ (q : ℝ) / (k : ℝ) :=
    (le_div_iff₀ hkR).mpr (by linarith [h1])
  have hx2 : |((A.card : ℝ) / Real.sqrt (q : ℝ)) ^ 2 - 2| ≤ 1 / (k : ℝ) := by
    have hfac : ((A.card : ℝ) / Real.sqrt (q : ℝ)) ^ 2 - 2
        = ((A.card : ℝ) ^ 2 - 2 * (q : ℝ)) / (q : ℝ) := by
      field_simp
      rw [Real.sq_sqrt (le_of_lt hq)]
      ring
    rw [hfac, abs_div, abs_of_pos hq, div_le_iff₀ hq]
    calc |(A.card : ℝ) ^ 2 - 2 * (q : ℝ)| ≤ (q : ℝ) / (k : ℝ) := hstep
      _ = 1 / (k : ℝ) * (q : ℝ) := by ring
  -- `|x - √2| ≤ |x² - 2|`
  have hx0 : (0 : ℝ) ≤ (A.card : ℝ) / Real.sqrt (q : ℝ) := by positivity
  have hmain : |((A.card : ℝ) / Real.sqrt (q : ℝ)) - Real.sqrt 2| ≤ 1 / (k : ℝ) := by
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hfac : ((A.card : ℝ) / Real.sqrt (q : ℝ)) ^ 2 - 2
        = (((A.card : ℝ) / Real.sqrt (q : ℝ)) - Real.sqrt 2)
          * (((A.card : ℝ) / Real.sqrt (q : ℝ)) + Real.sqrt 2) := by
      nlinarith [hsq2]
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hge : (1 : ℝ)
        ≤ ((A.card : ℝ) / Real.sqrt (q : ℝ)) + Real.sqrt 2 := by linarith
    rw [hfac, abs_mul,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ (A.card : ℝ) / Real.sqrt (q : ℝ) + Real.sqrt 2)] at hx2
    have habs : |((A.card : ℝ) / Real.sqrt (q : ℝ)) - Real.sqrt 2|
        ≤ |((A.card : ℝ) / Real.sqrt (q : ℝ)) - Real.sqrt 2|
          * (((A.card : ℝ) / Real.sqrt (q : ℝ)) + Real.sqrt 2) := by
      have hnn : (0 : ℝ) ≤ |((A.card : ℝ) / Real.sqrt (q : ℝ)) - Real.sqrt 2| := abs_nonneg _
      nlinarith
    exact le_trans habs hx2
  exact lt_of_le_of_lt hmain hklt
