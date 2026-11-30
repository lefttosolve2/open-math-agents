import OMAStatements.S_mo_239355

theorem OMA.solution : type_of% @OMA.S_mo_239355.main := by
  constructor
  · intro X R hR
    refine ⟨Function.argmin (fun j => (R j).card), fun j hj => ?_⟩
    exact Finset.eq_of_subset_of_card_le (hR hj)
      (Function.argmin_le (fun j => (R j).card) j)
  · intro k
    refine ⟨fun n => if n ≤ k then Finset.univ
      else Finset.univ.filter (fun p : Fin 2 × Fin 2 => p.1 = p.2), ?_, ?_, ?_, ?_⟩
    · intro n m hnm
      dsimp only
      by_cases hn : n ≤ k
      · rw [if_pos hn]
        exact Finset.subset_univ _
      · have hm : ¬ m ≤ k := by omega
        rw [if_neg hn, if_neg hm]
    · intro n
      dsimp only
      by_cases hn : n ≤ k
      · simp only [if_pos hn, Finset.mem_univ]
        exact ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
      · simp only [if_neg hn, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
    · intro j hj
      dsimp only
      rw [if_pos hj]
    · dsimp only
      rw [if_neg (by omega)]
      decide
