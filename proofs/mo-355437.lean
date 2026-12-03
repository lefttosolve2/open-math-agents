import OMAStatements.S_mo_355437

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_355437.main := by
  intro Ω _ μ X m h n hh hn
  refine ⟨?_, integral_nonneg fun ω => sq_nonneg _⟩
  have hn0 : 0 < n := lt_trans hh hn
  have hlog : Real.log (h / n) < 0 :=
    Real.log_neg (div_pos hh hn0) ((div_lt_one hn0).mpr hn)
  exact mul_neg_of_pos_of_neg hh hlog
