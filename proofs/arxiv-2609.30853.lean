import OMAStatements.S_arxiv_2609_30853

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30853.main := by
  intro e hnonneg hstart hrec n
  have hsmall : e 0 ≤ (1 / 8 : ℝ) := by norm_num at hstart ⊢; linarith
  have hhalf : ∀ k, e k ≤ e 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have h := hrec k
      have hp := hnonneg k
      nlinarith
  induction n with
  | zero => simp
  | succ n ih =>
    have h := hrec n
    have hp := hnonneg n
    have hb := hhalf n
    have hpw : 0 ≤ (1 / 2 : ℝ)^n := pow_nonneg (by norm_num) _
    rw [pow_succ]
    nlinarith