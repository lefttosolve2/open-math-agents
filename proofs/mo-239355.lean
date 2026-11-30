import OMAStatements.S_mo_239355

theorem OMA.solution : type_of% @OMA.S_mo_239355.main := by
  constructor
  · intro X R hR
    obtain ⟨i, hi⟩ := WellFoundedLT.antitone_chain_condition hR
    exact ⟨i, fun j hj => (hi j hj).symm⟩
  · intro k
    let R (n : ℕ) : Finset (Fin 2 × Fin 2) :=
      if n ≤ k then Finset.univ else Finset.univ.filter (fun p => p.1 = p.2)
    refine ⟨R, ?_, ?_, fun j hj => if_pos hj, ?_⟩
    · intro i j hij
      by_cases hi : i ≤ k
      · simp [R, hi]
      · have hj : ¬ j ≤ k := fun hj => hi (hij.trans hj)
        simp [R, hi, hj]
    · intro n
      by_cases hn : n ≤ k
      · simpa only [R, if_pos hn, Finset.mem_univ] using
          (show Equivalence (fun _ _ : Fin 2 => True) from ⟨fun _ => trivial, id, fun _ _ => trivial⟩)
      · simpa only [R, if_neg hn, Finset.mem_filter, Finset.mem_univ, true_and] using
          (show Equivalence (fun x y : Fin 2 => x = y) from ⟨fun _ => rfl, Eq.symm, Eq.trans⟩)
    · intro h
      have hmem : ((0, 1) : Fin 2 × Fin 2) ∈ R (k + 1) := by rw [h]; simp
      simp [R, show ¬ k + 1 ≤ k by omega] at hmem
