import OMAStatements.S_mo_149397

theorem OMA.solution : type_of% @OMA.S_mo_149397.main := by
  intro n hn X t h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : (∑ _i : Fin n, t) ≤ ∑ i, X i := by
    simpa [mul_comm] using (le_div_iff₀ hn').mp h
  have hnon : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, hi, hti⟩ := Finset.exists_le_of_sum_le hnon hs
  exact ⟨i, hti⟩