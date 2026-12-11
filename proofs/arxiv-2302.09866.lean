import OMAStatements.S_arxiv_2302_09866

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_09866.main := fun μ _ X hX a b hab => by
  have := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hX hab
  rwa [show (‖b - a‖₊ / 2) ^ 2 = ⟨(b - a) ^ 2 / 4, by positivity⟩ by ext; simp [div_pow]; norm_num; rfl] at this
