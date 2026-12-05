import OMAStatements.S_mo_441973

theorem OMA.solution : type_of% @OMA.S_mo_441973.main := by
  constructor
  · norm_num
  constructor
  · convert (((hasDerivAt_const (𝕜 := ℝ) (0 : ℝ) 0).pow 2).sub
        (((hasDerivAt_id (0 : ℝ)).pow 2).mul ((hasDerivAt_id (0 : ℝ)).sub_const 1))) using 1 <;> try norm_num <;> ext x <;> simp
  constructor
  · convert (((hasDerivAt_id (0 : ℝ)).pow 2).sub
        (((hasDerivAt_const (𝕜 := ℝ) (0 : ℝ) 0).pow 2).mul
          ((hasDerivAt_const (𝕜 := ℝ) (0 : ℝ) 0).sub_const 1))) using 1 <;> try norm_num <;> ext x <;> simp
  · intro x y
    ring