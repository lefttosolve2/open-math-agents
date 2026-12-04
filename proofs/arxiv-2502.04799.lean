import OMAStatements.S_arxiv_2502_04799

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_04799.main := by
  intro a b k ha hb hab _
  have ha' : 0 < a := by linarith
  have hL : 0 < Real.log a := Real.log_pos (by linarith)
  have hterm (j : ℕ) : Real.log (Real.log (a*b j / b (j+1))) ≤
      (Real.log (b j) - Real.log (b (j+1))) / Real.log a + Real.log (Real.log a) := by
    have hd : 1 < a*b j / b (j+1) := by
      apply (lt_div_iff₀ (hb _)).mpr
      linarith [hab j, hb (j+1)]
    have hp := Real.log_pos hd
    have ht := Real.log_le_sub_one_of_pos (div_pos hp hL)
    rw [Real.log_div hp.ne' hL.ne'] at ht
    have he : Real.log (a*b j / b (j+1)) / Real.log a - 1 =
        (Real.log (b j) - Real.log (b (j+1))) / Real.log a := by
      rw [Real.log_div (mul_ne_zero ha'.ne' (hb j).ne') (hb _).ne',
        Real.log_mul ha'.ne' (hb j).ne']
      field_simp [hL.ne']
      ring
    linarith [he]
  calc
    _ ≤ ∑ j ∈ range k, ((Real.log (b j)-Real.log (b (j+1))) / Real.log a +
      Real.log (Real.log a)) := sum_le_sum fun j _ => hterm j
    _ = _ := by
      rw [sum_add_distrib, ← sum_div, sum_range_sub', Real.log_div (hb _).ne' (hb _).ne']
      simp [nsmul_eq_mul]
