import OMAStatements.S_mse_383918
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_383918.main := by
  refine ⟨?_, ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  intro a b c ha hb hc hs hq
  have schur : 0 ≤ a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) := by
    rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
      rcases le_total a c with h3 | h3 <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
        mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3),
        mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3),
        sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c), ha, hb, hc]
  rw [le_div_iff₀ hq]
  have hc' : c = 1 - a - b := by linarith
  subst hc'
  nlinarith [schur, sq_nonneg (a - b), sq_nonneg (a + 2 * b - 1), sq_nonneg (2 * a + b - 1)]
