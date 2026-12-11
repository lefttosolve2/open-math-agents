import OMAStatements.S_arxiv_2502_04799

open scoped BigOperators

private lemma telescope (f : ℕ → ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range k, (f j - f (j + 1))) = f 0 - f k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_04799.main := by
  intro a b k ha hb hratio _
  have ha₀ : 0 < a := by linarith
  have hlog : 0 < Real.log a := Real.log_pos (by linarith)
  have hstep (j : ℕ) :
      Real.log (Real.log (a * b j / b (j + 1))) ≤
        (Real.log (b j) - Real.log (b (j + 1))) / Real.log a +
          Real.log (Real.log a) := by
    have hratio₁ : 1 < a * b j / b (j + 1) := by
      apply (lt_div_iff₀ (hb _)).2
      linarith [hratio j, hb (j + 1)]
    have hx := Real.log_pos hratio₁
    have hlog_ratio :
        Real.log (a * b j / b (j + 1)) =
          Real.log a + Real.log (b j) - Real.log (b (j + 1)) := by
      rw [Real.log_div (mul_ne_zero ha₀.ne' (hb j).ne') (hb _).ne',
        Real.log_mul ha₀.ne' (hb j).ne']
    have h := Real.log_le_sub_one_of_pos (div_pos hx hlog)
    rw [Real.log_div hx.ne' hlog.ne'] at h
    rw [hlog_ratio] at h ⊢
    calc
      _ ≤ (Real.log a + Real.log (b j) - Real.log (b (j + 1))) / Real.log a
          - 1 + Real.log (Real.log a) := by linarith
      _ = _ := by field_simp; ring
  calc
    _ ≤ ∑ j ∈ Finset.range k,
        ((Real.log (b j) - Real.log (b (j + 1))) / Real.log a +
          Real.log (Real.log a)) := Finset.sum_le_sum (fun j _ => hstep j)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, telescope,
        Real.log_div (hb 0).ne' (hb k).ne']
      simp
