import OMAStatements.S_oeis_a339415

open OMA.S_oeis_a339415

theorem OMA.solution : type_of% @OMA.S_oeis_a339415.main := by
  intro goldbach p q ⟨hp, hpp, hqp, hpq, _, h4⟩
  have hpodd := hpp.odd_of_ne_two (by omega)
  have hqodd := hqp.odd_of_ne_two (by omega)
  obtain ⟨u, hu⟩ := hpodd
  obtain ⟨v, hv⟩ := hqodd
  have hr : (p + q) / 2 = 2 * ((p + q) / 4) := by omega
  have hmin : 4 ≤ (p + q) / 2 := by omega
  refine ⟨⟨(p + q) / 4, by omega⟩, hmin, ?_⟩
  obtain ⟨s, t, hs, ht, hsum⟩ := goldbach ((p + q) / 4) (by omega)
  have hmem (x y : ℕ) (hx : x.Prime) (hy : y.Prime) (hxy : x ≤ y)
      (hadd : x + y = (p + q) / 2) :
      x ∈ (Finset.range (((p + q) / 2) / 2 + 1)).filter
        (fun z => z.Prime ∧ (((p + q) / 2) - z).Prime) := by
    have he : (p + q) / 2 - x = y := by omega
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hx, he ▸ hy⟩
  have hn : ((Finset.range (((p + q) / 2) / 2 + 1)).filter
      (fun z => z.Prime ∧ (((p + q) / 2) - z).Prime)).Nonempty := by
    rcases le_total s t with h | h
    · exact ⟨s, hmem s t hs ht h (by omega)⟩
    · exact ⟨t, hmem t s ht hs h (by omega)⟩
  obtain ⟨x, hx⟩ := hn
  have hm : (q - p) * Int.natAbs ((p : ℤ) + q - 4 * x) / 4 ∈ row p q := by
    unfold row
    rw [List.mem_mergeSort]
    have mapped := List.mem_map_of_mem
      (f := fun s : ℕ => (q - p) * Int.natAbs ((p : ℤ) + q - 4 * s) / 4)
      (Finset.mem_toList.mpr hx)
    exact mapped
  exact List.ne_nil_of_mem hm
