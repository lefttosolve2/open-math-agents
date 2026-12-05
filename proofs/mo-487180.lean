import OMAStatements.S_mo_487180

/- The four functions and the two carry bounds are from Solfanbtc's
counterexample. Indexing the family makes the comparisons uniform. -/
open OMA.S_mo_487180

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487180.main) := by
  classical
  intro h
  let L : Fin 4 → List ℕ := ![[1,1,1,2,3], [1,1,2,2,2], [1,1,3,3], [2,2,2,2]]
  let F i := floorSum (L i)
  obtain ⟨x, _, _, hf, less⟩ := h (Finset.univ.image F) (Finset.univ_nonempty.image _) (by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index]
    rintro _ i rfl
    exact ⟨L i, by fin_cases i <;> decide, rfl⟩)
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
  have compare (j : Fin 4) : F i x < F j x ∨
      (F i (1/3) = F j (1/3) ∧ F i (1/2) = F j (1/2)) := by
    by_cases e : F j = F i
    · simp [e]
    · exact Or.inl (less _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)) e)
  have carry (u v : ℝ) := And.intro (Int.le_floor_add u v) (Int.le_floor_add_floor u v)
  have h₂ := carry x x
  have h₃ := carry x (2*x)
  rw [← two_mul x] at h₂
  rw [show x + 2*x = 3*x by ring] at h₃
  fin_cases i <;> norm_num [Fin.forall_fin_succ, F, L, floorSum] at compare <;> omega

