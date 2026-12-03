import OMAStatements.S_mo_209075

open Filter
theorem OMA.solution : type_of% @OMA.S_mo_209075.main := by
  dsimp only
  refine ⟨?_, by norm_num, ?_, by norm_num, ?_⟩
  · intro t
    apply ((((Real.hasDerivAt_sin t).sub (Real.hasDerivAt_cos t)).add
      ((hasDerivAt_id t).neg.exp)).div_const 2).congr_deriv
    simp [id] <;> ring
  · intro t
    simp
  · have he := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    convert he.div_const 2 using 1
    · ext t
      dsimp
      ring
    · norm_num
