import OMAStatements.S_mo_511601

open OMA.S_mo_511601 in
theorem OMA.solution : type_of% @OMA.S_mo_511601.main := by
  refine ⟨ℕ, fun u v => (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 0 ∧ v = 3) ∨ (3 ≤ u ∧ v = u + 1),
    fun v => if v ≤ 1 then 0 else v - 1, ⟨0⟩, ?_, ?_, ?_, ?_⟩
  · intro v
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ 3 ≤ v) with h | h | h | h
    · exact ⟨3, by omega⟩
    · exact ⟨2, by omega⟩
    · exact ⟨3, by omega⟩
    · exact ⟨v + 1, by omega⟩
  · exact Subrelation.wf (fun {a b} h => by omega) wellFounded_lt
  · intro v
    refine ⟨?_, ?_⟩
    · rintro n ⟨u, hu, rfl⟩
      show (if u ≤ 1 then 0 else u - 1) + 1 ≤ (if v ≤ 1 then 0 else v - 1)
      split_ifs <;> omega
    · intro b hb
      show (if v ≤ 1 then 0 else v - 1) ≤ b
      rcases (by omega : v ≤ 1 ∨ v = 2 ∨ v = 3 ∨ 4 ≤ v) with h | h | h | h
      · rw [if_pos h]; exact Nat.zero_le _
      · have h1 : (if (1 : ℕ) ≤ 1 then 0 else 1 - 1) + 1 ≤ b := hb ⟨1, by omega, rfl⟩
        split_ifs at h1 ⊢ <;> omega
      · have h1 : (if (2 : ℕ) ≤ 1 then 0 else 2 - 1) + 1 ≤ b := hb ⟨2, by omega, rfl⟩
        split_ifs at h1 ⊢ <;> omega
      · have h1 : (if v - 1 ≤ 1 then 0 else v - 1 - 1) + 1 ≤ b := hb ⟨v - 1, by omega, rfl⟩
        split_ifs at h1 ⊢ <;> omega
  · rintro ⟨-, hv⟩
    obtain ⟨w, hw, hnw, -⟩ := hv 0 (by decide)
    have hw3 : w = 3 := by omega
    subst hw3
    exact hnw (by decide)
