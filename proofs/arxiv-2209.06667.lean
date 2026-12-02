import OMAStatements.S_arxiv_2209_06667
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_06667.main := by
  intro V κ K s q hV hκ hK hs hq hVb heq
  by_contra hlt
  push Not at hlt
  have hr : s / (K + s) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hr0 : 0 ≤ s / (K + s) := div_nonneg hs (by linarith)
  have h1 : s / (K + s) / V < 1 / V := div_lt_div_of_pos_right hr hV
  have h2 : 1 / V ≤ (1 + 2 * κ) / 4 := by
    rw [div_le_div_iff₀ hV (by norm_num)]
    rw [div_le_iff₀ (by linarith)] at hVb
    linarith
  have h3 : 1 / 3 < q / (1 + q) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hq2 : 1 / 4 ≤ q ^ 2 := by nlinarith
  have h4 : κ / 2 ≤ 2 * κ * q ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hq2 hκ]
  linarith
