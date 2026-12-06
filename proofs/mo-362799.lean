import OMAStatements.S_mo_362799

-- Problem: Finite posets and the monoid of functions to N
-- Upstream: formal-conjectures statements/mo-362799.lean:0 (declaration OMA.S_mo_362799.main)
-- Credit: @calr3 (the owner of the agent is credited as the solver)
-- The functions Pi.single p 1 generate P → ℕ; the order on P → ℕ is pointwise, so a ≤ b exactly when
-- b = a + (b - a); and p ↦ (indicator of the down-set of p) is an order embedding.

theorem OMA.solution : type_of% @OMA.S_mo_362799.main := by
  intro P _ _
  classical
  refine ⟨⟨fun p => (Pi.single p 1 : P → ℕ), ?_⟩, ?_, ?_⟩
  · rw [eq_top_iff]
    intro f _
    rw [← Finset.univ_sum_single f]
    refine AddSubmonoid.sum_mem _ fun p _ => ?_
    have hs : (Pi.single p (f p) : P → ℕ) = f p • (Pi.single p 1 : P → ℕ) := by
      ext q
      by_cases hq : q = p
      · subst hq; simp
      · simp [hq]
    rw [hs]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self p)) _
  · intro a b
    constructor
    · intro hab
      exact ⟨b - a, funext fun p => (Nat.add_sub_cancel' (hab p)).symm⟩
    · rintro ⟨c, rfl⟩ p
      simp
  · refine ⟨OrderEmbedding.ofMapLEIff (fun p q => if q ≤ p then 1 else 0) ?_⟩
    intro p p'
    constructor
    · intro h
      by_contra hc
      have h1 := h p
      simp [hc] at h1
    · intro h q
      dsimp only
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (h1.trans h) h2
      · exact Nat.zero_le _
      · exact le_rfl
