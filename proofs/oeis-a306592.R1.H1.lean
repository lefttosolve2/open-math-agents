import OMAReductions.R_oeis_a306592_R1

private def T := [0, 1, 2, 5, 7, 12, 15]

private lemma p : ∀ i < 7, OMA.S_oeis_a306592.IsGenPentagonal T[i]! := by
  intro i h
  refine ⟨([0, 1, -1, 2, -2, 3, -3] : List ℤ)[i]!, ?_⟩
  interval_cases i <;> norm_num [T]

theorem OMA.solution : OMA.R_oeis_a306592_R1.H1 := by
  have : ∀ n ≤ 300, ∃ a < 7, ∃ b < 6, ∃ c < 5, ∃ d < 5, ∃ e < 5, T[a]! ^ 2 + 2 * T[b]! ^ 2 + 3 * T[c]! ^ 2 + 4 * T[d]! ^ 2 + 5 * T[e]! ^ 2 = n := by
    decide +kernel
  intro n h
  obtain ⟨a, ha, b, hb, c, hc, d, hd, e, he, f⟩ := this n h
  exact ⟨_, _, _, _, _, p a ha, p b (by omega), p c (by omega), p d (by omega), p e (by omega), f⟩
