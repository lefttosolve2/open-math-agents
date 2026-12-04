import OMAStatements.S_mo_191932

open OMA.S_mo_191932

theorem OMA.solution : type_of% @OMA.S_mo_191932.main := by
  have h1 (a b c : ℤ) : S 1 a b c = 0 := by unfold S; ring
  have h3 (a b c : ℤ) : S 3 a b c = 24 * (a * b * c) := by unfold S; ring
  have h7 (a b c : ℤ) : S 7 a b c = -56 * (a * b * c) * Q a b c := by unfold S Q; ring
  constructor
  · intro a b c d e f
    refine ⟨by rw [h1, h1], fun hprod hQ => ⟨?_, ?_⟩⟩
    · simp only [h3, hprod]
    · simp only [h7, hprod, hQ]
  · intro u hu
    simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Q, h1, h3, h7]
