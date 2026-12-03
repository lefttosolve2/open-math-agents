import OMAStatements.S_mo_230847

open OMA.S_mo_230847

theorem OMA.solution : type_of% @OMA.S_mo_230847.main := by
  intro z w
  have hd : Matrix.det (Q z w) = ((Complex.normSq z + Complex.normSq w : ℝ) : ℂ) := by
    simp [Q, Matrix.det_fin_two, Complex.mul_conj, Complex.normSq]
    ring
  constructor
  · exact hd
  · intro h
    rw [hd]
    have hp : 0 < Complex.normSq z + Complex.normSq w := by
      rcases h with hz | hw
      · have := Complex.normSq_pos.mpr hz
        have := Complex.normSq_nonneg w
        linarith
      · have := Complex.normSq_pos.mpr hw
        have := Complex.normSq_nonneg z
        linarith
    exact_mod_cast (ne_of_gt hp)