import OMAStatements.S_mo_149397

/- If every X i < t then Σ X i < n·t, contradicting t ≤ (Σ X i)/n. -/

theorem OMA.solution : type_of% @OMA.S_mo_149397.main := by
  intro n hn X t h
  by_contra hc
  push_neg at hc
  have hlt : ∑ i, X i < ∑ _i : Fin n, t :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i _ => hc i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  rw [le_div_iff₀ (by exact_mod_cast hn)] at h
  linarith
