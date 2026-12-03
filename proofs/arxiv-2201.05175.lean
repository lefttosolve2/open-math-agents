import OMAStatements.S_arxiv_2201_05175

open OMA.S_arxiv_2201_05175 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2201_05175.main := by
  intro σ n j hS hA i
  have hAi := hA i
  have hAm := hA (i - 1)
  have hAp := hA (i + 1)
  have hSi := hS i
  have hSp := hS (i + 1)
  simp only [sub_add_cancel] at hAm
  unfold update
  simp only [add_sub_cancel_right]
  obtain ⟨hji, hji1, hji2⟩ := hAi
  obtain ⟨hjm, hjm1, hjm2⟩ := hAm
  obtain ⟨hjp, hjp1, hjp2⟩ := hAp
  obtain ⟨hn0, hn2, hpar⟩ := hSi
  obtain ⟨hp0, hp2, _⟩ := hSp
  refine ⟨by omega, by omega, ?_⟩
  obtain ⟨t, ht⟩ : ∃ t : ℤ, j (i - 1) - j i = 2 * t := by
    rcases hjm with h1 | h1 <;> rcases hji with h2 | h2
    · exact ⟨0, by omega⟩
    · exact ⟨1, by omega⟩
    · exact ⟨-1, by omega⟩
    · exact ⟨0, by omega⟩
  have e : n i + j (i - 1) - j i = n i + 2 * t := by omega
  rw [e]
  push_cast
  rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero, hpar]
