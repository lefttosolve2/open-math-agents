import OMAStatements.S_arxiv_2609_15157

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_15157.main := by
  intro P γ hP hsum
  set μ : ℝ := ∑ p ∈ P, (p : ℝ) * γ p ^ 2 with hμ
  have key : (∑ p ∈ P, (p : ℝ) ^ 2 * γ p ^ 2) - μ ^ 2
      = ∑ p ∈ P, γ p ^ 2 * ((p : ℝ) - μ) ^ 2 := by
    have e1 : ∑ p ∈ P, γ p ^ 2 * ((p : ℝ) - μ) ^ 2
        = ∑ p ∈ P, ((p : ℝ) ^ 2 * γ p ^ 2 - 2 * μ * ((p : ℝ) * γ p ^ 2) + μ ^ 2 * γ p ^ 2) := by
      apply Finset.sum_congr rfl
      intro p _
      ring
    rw [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum, ← hμ]
    ring
  have hnn : ∀ p ∈ P, 0 ≤ γ p ^ 2 * ((p : ℝ) - μ) ^ 2 := fun p _ => by positivity
  show 0 ≤ (∑ p ∈ P, (p : ℝ) ^ 2 * γ p ^ 2) - μ ^ 2 ∧
    ((∑ p ∈ P, (p : ℝ) ^ 2 * γ p ^ 2) - μ ^ 2 = 0 ↔ ∃ p, P = {p})
  rw [key]
  refine ⟨Finset.sum_nonneg hnn, ?_, ?_⟩
  · intro h0
    rw [Finset.sum_eq_zero_iff_of_nonneg hnn] at h0
    have hne : P.Nonempty := by
      rcases Finset.eq_empty_or_nonempty P with he | he
      · rw [he] at hsum
        simp at hsum
      · exact he
    obtain ⟨p0, hp0⟩ := hne
    have hall : ∀ p ∈ P, (p : ℝ) = μ := by
      intro p hp
      have h := h0 p hp
      have hg := (hP p hp).2.2
      rcases mul_eq_zero.mp h with h' | h'
      · linarith
      · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h'
        linarith
    refine ⟨p0, ?_⟩
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨hp0, ?_⟩
    intro x hx
    have := (hall x hx).trans (hall p0 hp0).symm
    exact_mod_cast this
  · rintro ⟨p, rfl⟩
    simp only [Finset.sum_singleton] at hsum hμ ⊢
    rw [hμ, hsum]
    ring
