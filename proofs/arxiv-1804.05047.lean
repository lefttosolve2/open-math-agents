import OMAStatements.S_arxiv_1804_05047
import Mathlib

/-!
Termwise `(q² - 1) q^(2 i) / ((q + 1) q^i) = (q - 1) q^i`, and
`(q - 1) (1 + q + ... + q^(a - 1)) = q^a - 1`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_05047.main := by
  intro q a hq
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq1 : (q : ℚ) + 1 ≠ 0 := by positivity
  have hterm : ∀ i : ℕ, (((q : ℚ) ^ 2 - 1) * (q : ℚ) ^ (2 * i)) /
      (((q : ℚ) + 1) * (q : ℚ) ^ i) = ((q : ℚ) - 1) * (q : ℚ) ^ i := by
    intro i
    rw [div_eq_iff (mul_ne_zero hq1 (pow_ne_zero i hq0))]
    ring
  constructor
  · simp only [hterm]
  · rw [← Finset.mul_sum, mul_geom_sum]
    ring
