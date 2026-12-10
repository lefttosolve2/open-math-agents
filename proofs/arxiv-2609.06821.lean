import OMAStatements.S_arxiv_2609_06821

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_06821.main := by
  intro V _ T _ hT
  intro leaves internal
  have hdeg : ∑ v, T.degree v = 2 * T.edgeFinset.card := T.sum_degrees_eq_twice_card_edges
  have hE : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  have hsum : ∑ v, ((T.degree v : ℤ) - 2) = -2 := by
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, hdeg]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    have : (T.edgeFinset.card : ℤ) + 1 = Fintype.card V := by exact_mod_cast hE
    linarith
  have hsplit : ∑ v ∈ leaves, ((T.degree v : ℤ) - 2) + ∑ v ∈ internal, ((T.degree v : ℤ) - 2)
      = ∑ v, ((T.degree v : ℤ) - 2) :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => T.degree v = 1) _
  have hl : ∑ v ∈ leaves, ((T.degree v : ℤ) - 2) = -(leaves.card : ℤ) := by
    rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℤ))]
    · simp
    · intro v hv
      have : T.degree v = 1 := (Finset.mem_filter.mp hv).2
      rw [this]; norm_num
  have h1 : (leaves.card : ℤ) = 2 + ∑ v ∈ internal, ((T.degree v : ℤ) - 2) := by linarith
  refine ⟨h1, fun h3 => ?_⟩
  have hi : ∑ v ∈ internal, ((T.degree v : ℤ) - 2) = (internal.card : ℤ) := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ))]
    · simp
    · intro v hv
      rw [h3 v hv]; norm_num
  linarith
