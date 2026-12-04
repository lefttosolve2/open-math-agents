import OMAStatements.S_mo_73004

theorem OMA.solution : type_of% @OMA.S_mo_73004.main := by
  refine ⟨fun n hn perms => ?_, fun n => ?_⟩
  · refine ⟨fun _ => 0, fun s => ∑ i, (if s i then (1 : ℝ) else 0), fun p _ s => rfl, ?_,
      fun _ => false, fun _ => true, rfl, ?_⟩
    · intro p _ s
      exact Equiv.sum_comp p (fun i => if s i then (1 : ℝ) else 0)
    · intro h
      simp at h
      have h' : n = 0 := by exact_mod_cast h.symm
      omega
  · refine ⟨fun s => ((Fintype.equivFin (Fin n → Bool) s : ℕ) : ℝ), fun p hp s => ?_, ?_⟩
    · rw [Set.mem_singleton_iff] at hp; subst hp; rfl
    · intro reps hreps
      have hall : reps = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro s
        obtain ⟨t, ht, hts⟩ := hreps s
        have : t = s := by
          have h1 : (Fintype.equivFin (Fin n → Bool) t : ℕ) = Fintype.equivFin (Fin n → Bool) s := by
            simp only at hts
            exact_mod_cast hts
          exact (Fintype.equivFin _).injective (Fin.ext h1)
        rw [← this]; exact ht
      rw [hall, Finset.card_univ]
      simp
