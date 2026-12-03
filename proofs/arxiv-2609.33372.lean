import OMAStatements.S_arxiv_2609_33372

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_33372.main := by
  have h1 : ∀ (r s c : ℝ) (u z m : ℕ → ℝ), z 0 = 0 → m 0 = 0 →
      (∀ k, z (k + 1) = r * z k + u k) → (∀ k, m (k + 1) = s * m k + c * z k) →
      ∀ k, m (k + 2) = (r + s) * m (k + 1) - r * s * m k + c * u k := by
    intro r s c u z m _ _ hz hm k
    linear_combination hm (k + 1) + c * hz k - r * hm k
  have h2 : ∀ (r s c : ℝ) (u z m z' m' : ℕ → ℝ), z 0 = 0 → m 0 = 0 → z' 0 = 0 → m' 0 = 0 →
      (∀ k, z (k + 1) = r * z k + u k) → (∀ k, m (k + 1) = s * m k + c * z k) →
      (∀ k, z' (k + 1) = s * z' k + u k) → (∀ k, m' (k + 1) = r * m' k + c * z' k) →
      ∀ k, m' k = m k := by
    intro r s c u z m z' m' hz0 hm0 hz0' hm0' hz hm hz' hm'
    have A := h1 r s c u z m hz0 hm0 hz hm
    have B := h1 s r c u z' m' hz0' hm0' hz' hm'
    have key : ∀ k, m' k = m k ∧ m' (k + 1) = m (k + 1) := by
      intro k
      induction k with
      | zero =>
        refine ⟨by rw [hm0, hm0'], ?_⟩
        rw [hm 0, hm' 0, hm0, hm0', hz0, hz0']; ring
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        rw [B k, A k, ih.1, ih.2]
        ring
    exact fun k => (key k).1
  refine ⟨h1, h2, ?_⟩
  intro c u z m z' m' hz0 hm0 hz0' hm0' hz hm hz' hm'
  have e1 : -(-0.4 : ℝ) = 1 + (-0.6 : ℝ) := by norm_num
  have e2 : (1 + (-0.8 : ℝ)) = -(-0.2 : ℝ) := by norm_num
  rw [e1] at hz'
  rw [e2] at hm'
  exact h2 _ _ c u z m z' m' hz0 hm0 hz0' hm0' hz hm hz' hm'
