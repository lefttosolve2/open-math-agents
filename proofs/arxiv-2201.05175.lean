import OMAStatements.S_arxiv_2201_05175

open OMA.S_arxiv_2201_05175

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_05175.main := by
  intro σ n j hn hj i
  have hi := hn i
  have hip := hn (i + 1)
  have hji := hj i
  have hjim := hj (i - 1)
  have hjip := hj (i + 1)
  have hjim_le : n i ≤ 1 → j (i - 1) = 1 := by
    simpa [sub_add_cancel] using hjim.2.2
  refine ⟨?_, ?_, ?_⟩
  · unfold update
    rcases hji.1 with h1 | h1 <;> rcases hjim.1 with h2 | h2
    · by_cases hle : n i ≤ 1
      · have := hji.2.1 hle; omega
      · omega
    · by_cases hle : n i ≤ 1
      · have := hji.2.1 hle; omega
      · omega
    · omega
    · by_cases hle : n i ≤ 1
      · have := hjim_le hle; omega
      · omega
  · unfold update
    have hsub : i + 1 - 1 = i := add_sub_cancel_right i 1
    rw [hsub]
    rcases hji.1 with h1 | h1
    · right
      rcases hjip.1 with h3 | h3
      · by_cases hle : n (i + 1) ≤ 1
        · have := hjip.2.1 hle; omega
        · omega
      · omega
    · left
      rcases hjim.1 with h2 | h2
      · omega
      · by_cases hle : n i ≤ 1
        · have := hjim_le hle; omega
        · omega
  · unfold update
    have hcast : ∀ x : ℤ, (x = 1 ∨ x = -1) → (x : ZMod 2) = 1 := by
      rintro x (rfl | rfl) <;> decide
    rw [Int.cast_sub, Int.cast_add, hi.2.2, hcast _ hjim.1, hcast _ hji.1]
    ring
