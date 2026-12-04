import OMAStatements.S_mo_378857

theorem OMA.solution : type_of% @OMA.S_mo_378857.main := by
  constructor
  · intro ι R _ _ _ U
    rw [Matrix.permanent]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro σ _ hσ
    simp only [OMA.S_mo_378857.matchings, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    push Not at hσ
    obtain ⟨j, hj⟩ := hσ
    exact Finset.prod_eq_zero (Finset.mem_univ j) hj
  · refine ⟨!![(2 : ZMod 7), 2; 2, 5], ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> decide
    · have hall : OMA.S_mo_378857.matchings !![(2 : ZMod 7), 2; 2, 5] = Finset.univ := by
        ext σ
        simp only [OMA.S_mo_378857.matchings, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro j
        have hne : ∀ a b : Fin 2, (!![(2 : ZMod 7), 2; 2, 5] : Matrix (Fin 2) (Fin 2) (ZMod 7)) a b ≠ 0 := by
          intro a b
          fin_cases a <;> fin_cases b <;> decide
        exact hne (σ j) j
      rw [hall, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      decide
    · rw [Matrix.permanent]
      decide
