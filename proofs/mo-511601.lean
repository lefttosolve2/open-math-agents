import OMAStatements.S_mo_511601

open OMA.S_mo_511601 Set

theorem OMA.solution : type_of% @OMA.S_mo_511601.main := by
  let E (u v : ℕ) : Prop := if u = 0 then v = 3 else v = u + 1
  let r (v : ℕ) := v - 1
  refine ⟨ℕ, E, r, ⟨0⟩, ?_, ?_, ?_, ?_⟩
  · intro u
    by_cases h : u = 0
    · exact ⟨3, by simp [E, h]⟩
    · exact ⟨u + 1, by simp [E, h]⟩
  · apply (measure id).wf.mono
    intro u v h
    change u < v
    unfold E at h
    split_ifs at h <;> omega
  · intro v
    constructor
    · rintro n ⟨u, hu, rfl⟩
      unfold E at hu
      dsimp [r]
      split_ifs at hu <;> omega
    · intro b hb
      by_cases hv : v ≤ 1
      · change v - 1 ≤ b
        omega
      · apply hb
        refine ⟨v - 1, ?_, ?_⟩
        · simp [E, show v - 1 ≠ 0 by omega, show v - 1 + 1 = v by omega]
        · dsimp [r]
          omega
  · rintro ⟨_, h⟩
    obtain ⟨v, hv, hne, _⟩ := h 0 (by decide)
    have : v = 3 := by simpa [E] using hv
    subst v
    exact hne (by decide)
