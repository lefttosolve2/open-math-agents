import OMAStatements.S_mo_73004
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_73004.main := by
  classical
  refine ⟨?_, ?_⟩
  · intro n hn perms
    refine ⟨fun _ => 0, fun s => ∑ i, (if s i = true then (1:ℝ) else 0), ?_, ?_,
      fun _ => false, fun _ => true, rfl, ?_⟩
    · intro p _ s
      rfl
    · intro p _ s
      exact Equiv.sum_comp p (fun i => if s i = true then (1:ℝ) else 0)
    · simp only [Bool.false_eq_true, if_false, if_true, Finset.sum_const_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
      intro h
      linarith
  · intro n
    refine ⟨fun s => ((Fintype.equivFin (Fin n → Bool) s : ℕ) : ℝ), ?_, ?_⟩
    · intro p hp s
      rw [Set.mem_singleton_iff] at hp
      subst hp
      rfl
    · intro reps hreps
      have huniv : reps = Finset.univ := by
        rw [Finset.eq_univ_iff_forall]
        intro s
        obtain ⟨t, ht, hts⟩ := hreps s
        have h1 : (Fintype.equivFin (Fin n → Bool) t : ℕ) = (Fintype.equivFin (Fin n → Bool) s : ℕ) := by
          have hts' : ((Fintype.equivFin (Fin n → Bool) t : ℕ) : ℝ) = ((Fintype.equivFin (Fin n → Bool) s : ℕ) : ℝ) := hts
          exact_mod_cast hts'
        have h2 : t = s := (Fintype.equivFin (Fin n → Bool)).injective (Fin.val_injective h1)
        rw [← h2]
        exact ht
      rw [huniv, Finset.card_univ]
      simp [Fintype.card_bool]
