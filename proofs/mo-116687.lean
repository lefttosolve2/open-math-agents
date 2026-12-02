import OMAStatements.S_mo_116687

theorem OMA.solution : type_of% @OMA.S_mo_116687.main := by
  intro p _ a b
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    have hfilt : (Finset.univ.filter fun x : ZMod p => a - x = 0 ∧ a - x = 0) = {a} := by
      ext x
      simp [sub_eq_zero, eq_comm]
    rw [hfilt, Finset.card_singleton]
  · rw [if_neg hab]
    have hfilt : (Finset.univ.filter fun x : ZMod p => a - x = 0 ∧ b - x = 0) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        sub_eq_zero]
      rintro ⟨rfl, h⟩
      exact hab h.symm
    rw [hfilt, Finset.card_empty]
