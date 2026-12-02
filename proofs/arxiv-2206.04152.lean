import OMAStatements.S_arxiv_2206_04152

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_04152.main := by
  intro G _ A₁ S₀ S₁ _ hS₀ _ hfi
  classical
  have word : ∀ g : G, ∃ l : List G, (∀ x ∈ l, x ∈ S₀ ∨ x⁻¹ ∈ S₀) ∧ l.prod = g := by
    intro g
    have hg : g ∈ (Subgroup.closure (S₀ : Set G)).toSubmonoid := by
      rw [Subgroup.mem_toSubmonoid, hS₀]
      exact Subgroup.mem_top g
    rw [Subgroup.closure_toSubmonoid] at hg
    obtain ⟨l, hl, hp⟩ := Submonoid.exists_list_of_mem_closure hg
    refine ⟨l, fun x hx => ?_, hp⟩
    rcases hl x hx with h | h
    · exact Or.inl h
    · exact Or.inr (Set.mem_inv.1 h)
  haveI : Finite (G ⧸ A₁) := A₁.finite_quotient_of_finiteIndex
  haveI := Fintype.ofFinite (G ⧸ A₁)
  choose L hL hLp using fun q : G ⧸ A₁ => word q.out
  refine ⟨Finset.univ.sup fun q => (L q).length, fun v w => ?_⟩
  let q : G ⧸ A₁ := ((v⁻¹ * w : G) : G ⧸ A₁)
  refine ⟨L q, hL q, Finset.le_sup (f := fun q => (L q).length) (Finset.mem_univ q),
    w⁻¹ * v * q.out, ?_, ?_⟩
  · have h1 : ((q.out : G) : G ⧸ A₁) = ((v⁻¹ * w : G) : G ⧸ A₁) := QuotientGroup.out_eq' q
    rw [QuotientGroup.eq] at h1
    have h2 := A₁.inv_mem h1
    have e : (q.out⁻¹ * (v⁻¹ * w))⁻¹ = w⁻¹ * v * q.out := by group
    rw [e] at h2
    exact h2
  · rw [hLp q]
    group
