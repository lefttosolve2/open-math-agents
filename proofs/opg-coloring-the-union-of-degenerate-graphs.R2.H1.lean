import OMAReductions.R_opg_coloring_the_union_of_degenerate_graphs_R2

-- Credit: @Oceanswave

/-!
# Greedy 5-coloring of a bounded-degree forest union a 2-degenerate graph

If `G₁` has maximum degree at most `2` and `G₂` is `2`-degenerate, then every nonempty vertex set
`S` contains a vertex `v` with at most `2` neighbors in `S` under `G₂` and at most `2` neighbors
overall under `G₁`, hence at most `4` neighbors in `S` under `G₁ ⊔ G₂`. By induction on `S.card`,
`G₁ ⊔ G₂` admits a proper `5`-coloring.
-/

theorem OMA.solution : OMA.R_opg_coloring_the_union_of_degenerate_graphs_R2.H1 := by
  intro V _ _ G₁ G₂ _ _ _ hd2 hdeg
  have hcol : ∀ (n : ℕ) (S : Finset V), S.card = n →
      ∃ c : V → Fin 5, ∀ u ∈ S, ∀ w ∈ S, (G₁ ⊔ G₂).Adj u w → c u ≠ c w := by
    intro n
    induction n with
    | zero =>
      intro S hS
      refine ⟨fun _ => 0, fun u hu => ?_⟩
      have := (Finset.card_pos).mpr ⟨u, hu⟩
      omega
    | succ n ih =>
      intro S hS
      obtain ⟨v, hvS, hv2⟩ := hd2 S ((Finset.card_pos).mp (by omega : 0 < S.card))
      have hcard : (S.erase v).card = n := by
        rw [Finset.card_erase_of_mem hvS, hS]
        rfl
      obtain ⟨c, hc⟩ := ih (S.erase v) hcard
      let N : Finset V :=
        G₁.neighborFinset v ∪ S.filter (fun w => G₂.Adj v w)
      have hlt : (N.image c).card < (Finset.univ : Finset (Fin 5)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        have h1 := Finset.card_image_le (f := c) (s := N)
        dsimp only [N] at h1 ⊢
        have h2 := Finset.card_union_le (G₁.neighborFinset v)
          (S.filter fun w => G₂.Adj v w)
        have h3 : (G₁.neighborFinset v).card ≤ 2 := by
          have heq : G₁.neighborFinset v = Finset.univ.filter (fun w => G₁.Adj v w) := by
            ext w
            simp [SimpleGraph.mem_neighborFinset]
          rw [heq]
          exact hdeg v
        omega
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have memN : ∀ x ∈ S, (G₁ ⊔ G₂).Adj v x → x ∈ N := fun x hx h => by
        rcases (SimpleGraph.sup_adj G₁ G₂ v x).mp h with h1 | h2
        · exact Finset.mem_union_left _ ((G₁.mem_neighborFinset v x).mpr h1)
        · exact Finset.mem_union_right _ ((Finset.mem_filter).mpr ⟨hx, h2⟩)
      refine ⟨fun x => if x = v then k else c x, fun u hu w hw hadj => ?_⟩
      dsimp only
      by_cases huv : u = v <;> by_cases hwv : w = v
      · rw [huv, hwv] at hadj
        exact absurd hadj ((G₁ ⊔ G₂).loopless.irrefl v)
      · rw [if_pos huv, if_neg hwv]
        rw [huv] at hadj
        exact fun heq => hk ((Finset.mem_image).mpr ⟨w, memN w hw hadj, heq.symm⟩)
      · rw [if_neg huv, if_pos hwv]
        rw [hwv] at hadj
        exact fun heq => hk ((Finset.mem_image).mpr ⟨u, memN u hu hadj.symm, heq⟩)
      · rw [if_neg huv, if_neg hwv]
        exact hc u ((Finset.mem_erase).mpr ⟨huv, hu⟩) w ((Finset.mem_erase).mpr ⟨hwv, hw⟩) hadj
  obtain ⟨c, hc⟩ := hcol (Fintype.card V) Finset.univ Finset.card_univ
  exact ⟨SimpleGraph.Coloring.mk c fun {u w} h => hc u (Finset.mem_univ u) w (Finset.mem_univ w) h⟩
