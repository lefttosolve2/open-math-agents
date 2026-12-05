import OMAStatements.S_mo_73004

-- Proof against a statement another account has sent (pull request 152067); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_73004.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_73004.main := by
  classical
  refine ⟨fun n hn perms => ?_, fun n => ?_⟩
  · refine ⟨fun _ => 0, fun s => ∑ i, (if s i = true then (1:ℝ) else 0), fun p _ s => rfl, ?_,
      fun _ => false, fun _ => true, rfl, ?_⟩
    · intro p _ s
      exact Equiv.sum_comp p (fun i => if s i = true then (1:ℝ) else 0)
    · simp only [Bool.false_eq_true, if_false, Finset.sum_const_zero, if_true, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have : (2:ℝ) ≤ n := by exact_mod_cast hn
      intro h; linarith
  · let e := Fintype.equivFin (Fin n → Bool)
    refine ⟨fun s => ((e s : ℕ) : ℝ), ?_, ?_⟩
    · intro p hp s
      rw [Set.mem_singleton_iff] at hp
      subst hp
      rfl
    · intro reps hreps
      have hall : reps = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro s
        obtain ⟨t, ht, hts⟩ := hreps s
        have hts' : ((e t : ℕ) : ℝ) = ((e s : ℕ) : ℝ) := hts
        have : e t = e s := Fin.ext (by exact_mod_cast hts')
        rw [← e.injective this]
        exact ht
      rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
