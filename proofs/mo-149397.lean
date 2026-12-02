import OMAStatements.S_mo_149397

theorem OMA.solution : type_of% @OMA.S_mo_149397.main := by
  intro n hn X t ht
  by_contra h
  push Not at h
  have hsum : ∑ i : Fin n, X i < ∑ _i : Fin n, t :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
      (fun i _ => h i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [le_div_iff₀ hn'] at ht
  linarith
