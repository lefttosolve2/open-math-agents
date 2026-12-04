import OMAStatements.S_oeis_a362465

theorem OMA.solution : type_of% @OMA.S_oeis_a362465.main := by
  intro n _ _ ⟨i, hi⟩
  unfold OMA.S_oeis_a362465.a
  have hmem : 2 ∈ {k : ℕ | 2 ≤ k ∧ OMA.S_oeis_a362465.IsSignedConsecPrimeSum (n : ℤ) k} := by
    refine ⟨le_rfl, i, ![-1, 1], ?_, ?_⟩
    · intro j
      fin_cases j <;> simp
    · rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, add_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hi, Nat.cast_add]
      ring
  exact le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨2, hmem⟩ fun _ hk => hk.1)
