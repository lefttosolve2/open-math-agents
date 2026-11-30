import OMAStatements.S_oeis_a242165

open OMA.S_oeis_a242165

theorem OMA.solution : type_of% @OMA.S_oeis_a242165.main := by
  constructor
  · constructor
    · intro h m hm heven
      rcases heven with ⟨n, rfl⟩
      have hn : 2 ≤ n := by omega
      obtain ⟨k, hkn, h1, h2⟩ := h n hn
      exact ⟨n - k, n + k, h1, h2, by omega⟩
    · intro h n hn
      obtain ⟨x, y, hx, hy, hsum⟩ := h (2 * n) (by omega) ⟨n, by omega⟩
      by_cases hxy : x ≤ y
      · refine ⟨n - x, by omega, ?_, ?_⟩
        · have : n - (n - x) = x := by omega
          rw [this]; exact hx
        · have : n + (n - x) = y := by omega
          rw [this]; exact hy
      · refine ⟨n - y, by omega, ?_, ?_⟩
        · have : n - (n - y) = y := by omega
          rw [this]; exact hy
        · have : n + (n - y) = x := by omega
          rw [this]; exact hx
  · intro hG m hm heven
    obtain ⟨x, y, hx, hy, hsum⟩ := hG m hm heven
    exact ⟨x, y, ⟨x, 0, hx, by simp⟩, ⟨y, 0, hy, by simp⟩, hsum⟩
