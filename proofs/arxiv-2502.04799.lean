import OMAStatements.S_arxiv_2502_04799

namespace OMA.P_arxiv_2502_04799

open OMA.S_arxiv_2502_04799
open scoped BigOperators

theorem solution : type_of% @OMA.S_arxiv_2502_04799.main := by
  intro a b k ha hb hstep hk
  have ha_pos : 0 < a := by linarith
  have hloga_gt1 : 1 < Real.log a := by
    rw [Real.lt_log_iff_exp_lt ha_pos]
    linarith [Real.exp_one_lt_d9]
  have hloga_pos : 0 < Real.log a := by linarith
  have hterm : ∀ j, Real.log (Real.log (a * b j / b (j + 1))) ≤
      (Real.log (b j) - Real.log (b (j + 1))) / Real.log a + Real.log (Real.log a) := by
    intro j
    have hbj : 0 < b j := hb j
    have hbj1 : 0 < b (j + 1) := hb (j + 1)
    have hge2 : 2 ≤ a * b j / b (j + 1) := by
      rw [le_div_iff₀ hbj1]
      exact hstep j
    have hlog_pos : 0 < Real.log (a * b j / b (j + 1)) :=
      Real.log_pos (by linarith)
    have hdecomp : Real.log (a * b j / b (j + 1)) =
        Real.log a * (1 + (Real.log (b j) - Real.log (b (j + 1))) / Real.log a) := by
      rw [mul_div_assoc, Real.log_mul ha_pos.ne' (div_pos hbj hbj1).ne',
        Real.log_div hbj.ne' hbj1.ne']
      field_simp [hloga_pos.ne']
    have hfac_pos : 0 < 1 + (Real.log (b j) - Real.log (b (j + 1))) / Real.log a := by
      nlinarith
    rw [hdecomp, Real.log_mul hloga_pos.ne' hfac_pos.ne']
    have hle := Real.log_le_sub_one_of_pos hfac_pos
    linarith
  have hsum : (∑ j ∈ Finset.range k, Real.log (Real.log (a * b j / b (j + 1)))) ≤
      ∑ j ∈ Finset.range k,
        ((Real.log (b j) - Real.log (b (j + 1))) / Real.log a + Real.log (Real.log a)) :=
    Finset.sum_le_sum fun j _ => hterm j
  have hrhs : (∑ j ∈ Finset.range k,
      ((Real.log (b j) - Real.log (b (j + 1))) / Real.log a + Real.log (Real.log a))) =
      Real.log (b 0 / b k) / Real.log a + (k : ℝ) * Real.log (Real.log a) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_range_sub' (fun j => Real.log (b j)) k,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Real.log_div (hb 0).ne' (hb k).ne']
  linarith


end OMA.P_arxiv_2502_04799

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_04799.main :=
  OMA.P_arxiv_2502_04799.solution
