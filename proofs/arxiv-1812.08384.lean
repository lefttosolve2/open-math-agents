import OMAStatements.S_arxiv_1812_08384

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_08384.main := by
  have hS : ∀ k : ℕ, ∑ i ∈ Finset.range (2 * k + 1), (i + 2) / 2 = (k + 1) ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
      have a1 : (2 * k + 1 + 2) / 2 = k + 1 := by omega
      have a2 : (2 * k + 1 + 1 + 2) / 2 = k + 2 := by omega
      rw [a1, a2]
      ring
  refine ⟨fun n _ => ?_, fun t r s ht => ?_⟩
  · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [hS k]
      have a : (2 * k + 1) / 2 = k := by omega
      have e : (k + 1) ^ 2 = (k ^ 2 + k + 1) + k := by ring
      rw [a, e, Nat.add_sub_cancel, if_pos (by omega)]
      ring
    · rw [show 2 * k + 1 + 1 = (2 * k + 1) + 1 by ring, Finset.sum_range_succ, hS k]
      have a : (2 * k + 1 + 2) / 2 = k + 1 := by omega
      have b : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      rw [a, b, Nat.add_sub_cancel, if_neg (by omega)]
      ring
  · simp only [OMA.S_arxiv_1812_08384.j, OMA.S_arxiv_1812_08384.h, Int.cast_neg]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ring
    · field_simp
      ring
    · ring
    · ring
