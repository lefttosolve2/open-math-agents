import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1

-- Credit: @dogaozden

theorem OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1.H1_holds : OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1.H1 := by
  intro V _ G _ hE
  classical
  set n := Fintype.card V with hn
  let E := G.edgeFinset
  have hEc : G.edgeSet.ncard = E.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  let same : Finset V → Sym2 V → Prop := fun A e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ A ↔ y ∈ A)
  -- each edge is monochromatic for exactly half of the bipartitions
  have hhalf : ∀ e ∈ E,
      2 * ((Finset.univ : Finset (Finset V)).filter (fun A => same A e)).card = 2 ^ n := by
    intro e he
    induction e using Sym2.ind with
    | h u v =>
    have huv : u ≠ v := G.ne_of_adj (SimpleGraph.mem_edgeFinset.1 he)
    have hsame : ∀ A, same A s(u, v) ↔ (u ∈ A ↔ v ∈ A) := by
      intro A
      simp only [same, Sym2.mem_iff]
      constructor
      · intro h; exact h u (Or.inl rfl) v (Or.inr rfl)
      · rintro h x (rfl | rfl) y (rfl | rfl) <;> tauto
    let f : Finset V → Finset V := fun A => symmDiff A {v}
    have hf : ∀ A, f (f A) = A := fun A => symmDiff_symmDiff_cancel_right {v} A
    have hfv : ∀ A, (v ∈ f A ↔ ¬ v ∈ A) := by
      intro A; simp [f, Finset.mem_symmDiff]
    have hfu : ∀ A, (u ∈ f A ↔ u ∈ A) := by
      intro A; simp [f, Finset.mem_symmDiff, huv]
    have hcard : ((Finset.univ : Finset (Finset V)).filter (fun A => same A s(u, v))).card =
        ((Finset.univ : Finset (Finset V)).filter (fun A => ¬ same A s(u, v))).card := by
      apply Finset.card_nbij' f f
      · intro A hA
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_setOf_eq, hsame] at hA ⊢
        rw [hfu, hfv]; tauto
      · intro A hA
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_setOf_eq, hsame] at hA ⊢
        rw [hfu, hfv]; tauto
      · intro A _; exact hf A
      · intro A _; exact hf A
    have htot : ((Finset.univ : Finset (Finset V)).filter (fun A => same A s(u, v))).card +
        ((Finset.univ : Finset (Finset V)).filter (fun A => ¬ same A s(u, v))).card = 2 ^ n := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_finset]
    omega
  -- averaging
  have hsum : ∑ A : Finset V, 2 * (E.filter (same A)).card = E.card * 2 ^ n := by
    simp only [Finset.card_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.card_eq_sum_ones, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e he
    have := hhalf e he
    rw [Finset.card_filter] at this
    rw [one_mul, ← this, Finset.mul_sum]
  obtain ⟨A, hA⟩ : ∃ A : Finset V, 2 * (E.filter (same A)).card ≤ E.card := by
    by_contra hcon
    push_neg at hcon
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Finset V))
      (fun A _ => hcon A)
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_finset, smul_eq_mul] at hlt
    rw [← hn] at hlt
    have : 2 ^ n * E.card = E.card * 2 ^ n := Nat.mul_comm _ _
    omega
  refine ⟨E.filter (same A), ?_, ?_⟩
  · have h1 : (2 * (E.filter (same A)).card : ℝ) ≤ E.card := by exact_mod_cast hA
    rw [hEc] at hE
    push_cast at h1
    linarith
  · intro v c hc
    let col : (G.deleteEdges ((E.filter (same A) : Finset (Sym2 V)) : Set (Sym2 V))).Coloring Bool :=
      SimpleGraph.Coloring.mk (fun x => decide (x ∈ A)) (by
        intro x y hxy
        rw [SimpleGraph.deleteEdges_adj] at hxy
        obtain ⟨hadj, hnot⟩ := hxy
        have hmem : s(x, y) ∈ E := SimpleGraph.mem_edgeFinset.2 hadj
        have hns : ¬ same A s(x, y) := by
          intro hs
          exact hnot (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hmem, hs⟩))
        have hxy' : ¬ (x ∈ A ↔ y ∈ A) := by
          intro hiff
          apply hns
          intro a ha b hb
          rw [Sym2.mem_iff] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> tauto
        intro heq
        apply hxy'
        simpa using heq)
    exact (col.even_length_iff_congr c).2 Iff.rfl
