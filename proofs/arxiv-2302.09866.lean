import OMAStatements.S_arxiv_2302_09866

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_09866.main := by
  intro Ω _ μ _ X hm a b hIcc
  have hparam : (‖b - a‖₊ / 2) ^ 2 = (⟨(b - a) ^ 2 / 4, by positivity⟩ : NNReal) := by
    apply NNReal.eq
    change ((‖b - a‖₊ / 2) ^ 2 : ℝ) = (b - a) ^ 2 / 4
    rw [coe_nnnorm, Real.norm_eq_abs, div_pow, sq_abs]
    norm_num
  exact hparam ▸ hasSubgaussianMGF_of_mem_Icc hm hIcc
