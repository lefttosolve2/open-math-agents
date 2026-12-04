import OMAStatements.S_oeis_a234316

open OMA.S_oeis_a234316

theorem OMA.solution : type_of% @OMA.S_oeis_a234316.main := by
  intro goldbach n hn
  obtain ⟨p, q, hp, hq, hs⟩ := goldbach n hn
  have mem (x y : ℕ) (hx : x.Prime) (hy : y.Prime) (hxy : x + y = 2 * n)
      (hmax : y ≤ x) : x ∈ row n := by
    unfold row
    simp only [Finset.mem_sort, Finset.mem_filter, Finset.mem_Icc]
    have hsub : 2 * n - x = y := by omega
    exact ⟨⟨by omega, by omega⟩, hx, hsub ▸ hy⟩
  have h : p ∈ row n ∨ q ∈ row n := by
    rcases le_total q p with h | h
    · exact Or.inl (mem p q hp hq hs h)
    · exact Or.inr (mem q p hq hp (by omega) h)
  rcases h with h | h
  · exact List.length_pos_of_mem h
  · exact List.length_pos_of_mem h
