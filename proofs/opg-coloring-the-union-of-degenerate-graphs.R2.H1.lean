import OMAReductions.R_opg_coloring_the_union_of_degenerate_graphs_R2

-- Credit: @dogaozden

open OMA.S_opg_coloring_the_union_of_degenerate_graphs in
theorem OMA.R_opg_coloring_the_union_of_degenerate_graphs_R2.H1_holds : OMA.R_opg_coloring_the_union_of_degenerate_graphs_R2.H1 := by
  intro V _ _ G₁ G₂ _ _ _ hd2 hdeg
  classical
  let G := G₁ ⊔ G₂
  -- G is 4-degenerate
  have hdeg4 : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (S.filter fun w => G.Adj v w).card ≤ 4 := by
    intro S hS
    obtain ⟨v, hv, hv2⟩ := hd2 S hS
    refine ⟨v, hv, ?_⟩
    have hsub : (S.filter fun w => G.Adj v w) ⊆
        (Finset.univ.filter fun w => G₁.Adj v w) ∪ (S.filter fun w => G₂.Adj v w) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, G,
        SimpleGraph.sup_adj] at hw ⊢
      rcases hw.2 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hw.1, h⟩
    calc (S.filter fun w => G.Adj v w).card
        ≤ ((Finset.univ.filter fun w => G₁.Adj v w) ∪ (S.filter fun w => G₂.Adj v w)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter fun w => G₁.Adj v w).card + (S.filter fun w => G₂.Adj v w).card :=
          Finset.card_union_le _ _
      _ ≤ 2 + 2 := Nat.add_le_add (hdeg v) hv2
  -- greedy colouring of every vertex set
  have key : ∀ (m : ℕ) (S : Finset V), S.card = m → ∃ c : V → Fin 5,
      ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v := by
    intro m
    induction m with
    | zero =>
      intro S hS
      refine ⟨fun _ => 0, fun u hu => ?_⟩
      rw [Finset.card_eq_zero] at hS
      simp [hS] at hu
    | succ m ih =>
      intro S hS
      have hne : S.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨v, hv, hv4⟩ := hdeg4 S hne
      obtain ⟨c, hc⟩ := ih (S.erase v) (by rw [Finset.card_erase_of_mem hv]; omega)
      have hused : ((S.filter fun w => G.Adj v w).image c).card < (Finset.univ : Finset (Fin 5)).card := by
        calc ((S.filter fun w => G.Adj v w).image c).card ≤ (S.filter fun w => G.Adj v w).card :=
              Finset.card_image_le
          _ ≤ 4 := hv4
          _ < 5 := by norm_num
          _ = (Finset.univ : Finset (Fin 5)).card := by simp
      obtain ⟨col, -, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hused
      refine ⟨Function.update c v col, fun x hx y hy hxy => ?_⟩
      by_cases hxv : x = v
      · subst hxv
        have hyx : y ≠ x := fun h => G.irrefl (h ▸ hxy)
        rw [Function.update_self, Function.update_of_ne hyx]
        intro h
        apply hcol
        exact Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨hy, hxy⟩, h.symm⟩
      · by_cases hyv : y = v
        · subst hyv
          rw [Function.update_self, Function.update_of_ne hxv]
          intro h
          apply hcol
          exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, G.adj_symm hxy⟩, h⟩
        · rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
          exact hc x (Finset.mem_erase.2 ⟨hxv, hx⟩) y (Finset.mem_erase.2 ⟨hyv, hy⟩) hxy
  obtain ⟨c, hc⟩ := key _ Finset.univ rfl
  exact ⟨SimpleGraph.Coloring.mk c (fun {u v} h => hc u (Finset.mem_univ _) v (Finset.mem_univ _) h)⟩
