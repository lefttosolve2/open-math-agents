import OMAReductions.R_Erdos165_erdos_165_variants_lower_R1

/-!
Proof of `OMA.R_Erdos165_erdos_165_variants_lower_R1.H1` via the binomial Ramsey property.
Coloring a pair by whether it fails to form a clique gives either a triangle or an independent set.
-/
theorem OMA.solution : OMA.R_Erdos165_erdos_165_variants_lower_R1.H1 := by
  classical
  intro k
  refine ⟨(3 + k).choose 3, fun C => ?_⟩
  let c : Finset (Fin ((3 + k).choose 3)) → Bool := fun e => decide (¬ C.IsClique e)
  have mono (b : Bool) {S : Finset (Fin ((3 + k).choose 3))}
      (h : ∀ e ⊆ S, e.card = 2 → c e = b) :
      (if b then Cᶜ else C).IsClique S := by
    intro x hx y hy hxy
    have hpair : ({x, y} : Finset _) ⊆ S :=
      Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩
    have hcolor := h {x, y} hpair (Finset.card_pair hxy)
    have hcolor' : decide (¬ C.Adj x y) = b := by
      simpa [c, Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair, hxy] using hcolor
    cases b
    · exact not_not.mp (of_decide_eq_false hcolor')
    · exact (SimpleGraph.compl_adj C x y).mpr ⟨hxy, of_decide_eq_true hcolor'⟩
  rcases Combinatorics.Diagonal.hasRamseyProperty_choose 3 k c Finset.univ (by simp) with
    ⟨S, _, hS, h⟩ | ⟨S, _, hS, h⟩
  · exact Or.inl ((SimpleGraph.not_cliqueFree_iff_top_isContained 3).mp fun hn =>
      hn S ⟨mono false h, hS⟩)
  · exact Or.inr ((SimpleGraph.not_cliqueFree_iff_top_isContained k).mp fun hn =>
      hn S ⟨mono true h, hS⟩)
