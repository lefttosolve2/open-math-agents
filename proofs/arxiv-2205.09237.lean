import OMAStatements.S_arxiv_2205_09237

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_09237.main := by
  intro V _ _ G _ _ _ hdeg t q r ht hq hr hqr htq htr
  obtain ⟨a, haq, har⟩ : ∃ a ∈ q, a ∉ r := by
    by_contra! h
    exact hqr (hq.eq_of_ge hr.1 h).symm
  obtain ⟨b, hbr, hbq⟩ : ∃ b ∈ r, b ∉ q := by
    by_contra! h
    exact hqr (hr.eq_of_ge hq.1 h)
  have hat : a ∉ t := fun h => har (htr h)
  have hbt : b ∉ t := fun h => hbq (htq h)
  have hab : a ≠ b := fun h => har (h ▸ hbr)
  have hcard : (insert a (insert b t)).card = 5 := by
    rw [card_insert_of_notMem (by simp [hab, hat]), card_insert_of_notMem hbt, ht.card_eq]
  have closed_eq (v : V) (hv : v ∈ t) :
      insert a (insert b t) = insert v (G.neighborFinset v) := by
    apply eq_of_subset_of_card_le
    · have includeClique (s : Finset V) (hs : G.IsClique (s : Set V)) (hvs : v ∈ s) :
          s ⊆ insert v (G.neighborFinset v) := by
        intro z hz
        by_cases h : v = z
        · simp [h]
        · exact mem_insert_of_mem (G.mem_neighborFinset v z |>.mpr
            (hs (mem_coe.mpr hvs) (mem_coe.mpr hz) h))
      intro z hz
      simp only [mem_insert] at hz
      rcases hz with rfl | rfl | hz
      · exact includeClique q hq.1 (htq hv) haq
      · exact includeClique r hr.1 (htr hv) hbr
      · exact includeClique q hq.1 (htq hv) (htq hz)
    · rw [hcard, card_insert_of_notMem, G.card_neighborFinset_eq_degree]
      · exact Nat.succ_le_succ (hdeg v)
      · simp
  intro x hx y hy
  exact (closed_eq x hx).symm.trans (closed_eq y hy)
