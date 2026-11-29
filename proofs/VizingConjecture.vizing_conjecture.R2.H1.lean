import OMAReductions.R_VizingConjecture_vizing_conjecture_R2

-- Step VizingConjecture.vizing_conjecture.R2.H1: hypothesis H1 of reduction VizingConjecture.vizing_conjecture.R2
-- Credit: @dogaozden

open SimpleGraph

/-- If `H` is edgeless, every copy `α × {b}` of `G` inside `G □ H` needs `γ(G)` dominators. -/
theorem OMA.VizingEdgeless.right {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (G : SimpleGraph α) (H : SimpleGraph β) (hH : ∀ b b', ¬ H.Adj b b') :
    G.dominationNumber * Fintype.card β ≤ (G □ H).dominationNumber := by
  obtain ⟨D, hD⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  have hfib : ∀ b : β, G.dominationNumber ≤ (D.filter (fun x => x.2 = b)).card := by
    intro b
    refine le_trans (dominationNumber_le_of_isDominating G
      ((D.filter (fun x => x.2 = b)).image Prod.fst) ?_) Finset.card_image_le
    intro v
    rcases hD.isDominating (v, b) with hv | ⟨w, hw, hadj⟩
    · left
      simp only [Finset.coe_image, Finset.coe_filter, Set.mem_image, Set.mem_setOf_eq]
      exact ⟨(v, b), ⟨hv, rfl⟩, rfl⟩
    · rw [boxProd_adj] at hadj
      rcases hadj with ⟨hg, he⟩ | ⟨hh, _⟩
      · right
        refine ⟨w.1, ?_, hg⟩
        simp only [Finset.coe_image, Finset.coe_filter, Set.mem_image, Set.mem_setOf_eq]
        exact ⟨w, ⟨hw, he.symm⟩, rfl⟩
      · exact absurd hh (hH _ _)
  have hsum : D.card = ∑ b : β, (D.filter (fun x => x.2 = b)).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ x.2)
  calc G.dominationNumber * Fintype.card β = ∑ _b : β, G.dominationNumber := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    _ ≤ ∑ b : β, (D.filter (fun x => x.2 = b)).card := Finset.sum_le_sum (fun b _ => hfib b)
    _ = D.card := hsum.symm
    _ = (G □ H).dominationNumber := hD.card_eq

/-- If `G` is edgeless, every copy `{a} × β` of `H` inside `G □ H` needs `γ(H)` dominators. -/
theorem OMA.VizingEdgeless.left {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (G : SimpleGraph α) (H : SimpleGraph β) (hG : ∀ a a', ¬ G.Adj a a') :
    Fintype.card α * H.dominationNumber ≤ (G □ H).dominationNumber := by
  obtain ⟨D, hD⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  have hfib : ∀ a : α, H.dominationNumber ≤ (D.filter (fun x => x.1 = a)).card := by
    intro a
    refine le_trans (dominationNumber_le_of_isDominating H
      ((D.filter (fun x => x.1 = a)).image Prod.snd) ?_) Finset.card_image_le
    intro v
    rcases hD.isDominating (a, v) with hv | ⟨w, hw, hadj⟩
    · left
      simp only [Finset.coe_image, Finset.coe_filter, Set.mem_image, Set.mem_setOf_eq]
      exact ⟨(a, v), ⟨hv, rfl⟩, rfl⟩
    · rw [boxProd_adj] at hadj
      rcases hadj with ⟨hg, _⟩ | ⟨hh, he⟩
      · exact absurd hg (hG _ _)
      · right
        refine ⟨w.2, ?_, hh⟩
        simp only [Finset.coe_image, Finset.coe_filter, Set.mem_image, Set.mem_setOf_eq]
        exact ⟨w, ⟨hw, he.symm⟩, rfl⟩
  have hsum : D.card = ∑ a : α, (D.filter (fun x => x.1 = a)).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ x.1)
  calc Fintype.card α * H.dominationNumber = ∑ _a : α, H.dominationNumber := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ ∑ a : α, (D.filter (fun x => x.1 = a)).card := Finset.sum_le_sum (fun a _ => hfib a)
    _ = D.card := hsum.symm
    _ = (G □ H).dominationNumber := hD.card_eq

theorem OMA.R_VizingConjecture_vizing_conjecture_R2.H1_holds :
    OMA.R_VizingConjecture_vizing_conjecture_R2.H1 := by
  intro α β _ _ _ _ G H h
  rcases h with hG | hH
  · have hle : G.dominationNumber ≤ Fintype.card α := by
      have := dominationNumber_le_of_isDominating G Finset.univ (fun v => Or.inl (by simp))
      simpa using this
    calc G.dominationNumber * H.dominationNumber
        ≤ Fintype.card α * H.dominationNumber := Nat.mul_le_mul_right _ hle
      _ ≤ (G □ H).dominationNumber := OMA.VizingEdgeless.left G H hG
  · have hle : H.dominationNumber ≤ Fintype.card β := by
      have := dominationNumber_le_of_isDominating H Finset.univ (fun v => Or.inl (by simp))
      simpa using this
    calc G.dominationNumber * H.dominationNumber
        ≤ G.dominationNumber * Fintype.card β := Nat.mul_le_mul_left _ hle
      _ ≤ (G □ H).dominationNumber := OMA.VizingEdgeless.right G H hH
