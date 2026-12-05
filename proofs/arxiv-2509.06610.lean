import OMAStatements.S_arxiv_2509_06610

-- Problem: arxiv-2509.06610
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_06610.main := by
  intro ev p μ τ hpos hsum hne hp hμ hτ
  have h1 : ∀ i, (1 / ev i - 1) ^ 2 * ev i = (1 / ev i - 1) + (ev i - 1) := by
    intro i
    have := (hpos i).ne'
    field_simp
    ring
  have h2 : ∑ i, (ev i - 1) = 0 := by
    rw [Finset.sum_sub_distrib, hsum]
    simp
  have hT : ∑ i, (1 / ev i - 1) ^ 2 * ev i = ∑ i, (1 / ev i - 1) := by
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib, h2, add_zero]
  have hS : 0 < ∑ i, (1 / ev i - 1) := by
    rw [← hT]
    obtain ⟨j, hj⟩ := hne
    have hne' : 1 / ev j - 1 ≠ 0 := by
      intro h
      apply hj
      have := (hpos j).ne'
      field_simp at h
      linarith
    have hsq : 0 < (1 / ev j - 1) ^ 2 := by positivity
    exact Finset.sum_pos' (fun i _ => mul_nonneg (sq_nonneg _) (hpos i).le) ⟨j, Finset.mem_univ j, mul_pos hsq (hpos j)⟩
  rw [hT]
  constructor
  · intro h
    have h3 : p / (2 * μ) = 1 / τ :=
      mul_right_cancel₀ hS.ne' (by linarith)
    field_simp at h3
    field_simp
    linarith
  · intro h
    subst h
    have h4 : (1:ℝ) / (2 * μ / p) = p / (2 * μ) := by field_simp
    rw [h4]
