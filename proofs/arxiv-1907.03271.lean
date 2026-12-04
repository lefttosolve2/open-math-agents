import OMAStatements.S_arxiv_1907_03271

-- Problem: arxiv-1907.03271
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_03271.main := by
  intro a b c d e f g h ha hb hc hd he hf hg hh
  unfold OMA.S_arxiv_1907_03271.titsThree
  nlinarith [mul_nonneg ha hh, sq_nonneg (2 * a - b - c - d + e + f + g - 2 * h),
    sq_nonneg (3 * b - c - d - e - f + g), sq_nonneg (4 * c - 2 * d - 2 * e + f - g),
    sq_nonneg (2 * d - f - g), sq_nonneg (2 * e - f - g), sq_nonneg (f - g)]
