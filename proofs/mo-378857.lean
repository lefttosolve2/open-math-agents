import OMAStatements.S_mo_378857

open Matrix OMA.S_mo_378857

theorem OMA.solution : type_of% @OMA.S_mo_378857.main := by
  classical
  constructor
  · intro ι R _ _ _ U
    rw [Matrix.permanent, matchings, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro σ _
    split
    · rfl
    · rename_i h
      push Not at h
      obtain ⟨j, hj⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ j) hj
  · let U : Matrix (Fin 2) (Fin 2) (ZMod 7) := !![2, 2; -2, 2]
    have hU : ∀ i j, U i j ≠ 0 := by
      intro i j
      fin_cases i <;> fin_cases j <;> decide
    have hmatches : matchings U = Finset.univ := by
      ext σ
      simp [matchings, hU]
    refine ⟨U, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> decide
    · simp [hmatches, Fintype.card_perm]
    · let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
      have hσ : σ ≠ 1 := by
        intro h
        have hz := congrArg (fun τ : Equiv.Perm (Fin 2) => τ 0) h
        simp [σ] at hz
      have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, σ} := by
        symm
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        simp [Fintype.card_perm, Ne.symm hσ]
      rw [Matrix.permanent, hperm, Finset.sum_insert (by simpa using Ne.symm hσ),
        Finset.sum_singleton]
      simp only [Fin.prod_univ_two]
      change (2 : ZMod 7) * 2 + (-2) * 2 = 0
      ring
