import OMAStatements.S_arxiv_2502_20935

/-! Split n by its residue modulo four and find integral witnesses for the square.
Based on the earlier proof in the Left to Solve repository. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_20935.main := by
  intro n hn
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · refine ⟨k, 1, by omega, by decide, 0, ?_⟩
    push_cast
    ring
  have h : 0 < (k + 1) / 2 := by omega
  refine ⟨_, 2 * (2*k+1) * ((k+1)/2), h, by positivity, 0, ?_⟩
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k <;>
    simp [Nat.mul_add_div (by decide : 0 < 2), Nat.add_assoc] <;> ring
