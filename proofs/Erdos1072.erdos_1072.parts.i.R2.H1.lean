import OMAReductions.R_Erdos1072_erdos_1072_parts_i_R2

theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_parts_i_R2.H1 := by
  refine ⟨3, ?_⟩
  show Nat.Prime 3 ∧ Erdos1072.f 3 = 3 - 1
  refine ⟨Nat.prime_three, ?_⟩
  show sInf {n : ℕ | Nat.ModEq 3 (Nat.factorial n + 1) 0} = 2
  have h2 : (2 : ℕ) ∈ {n : ℕ | Nat.ModEq 3 (Nat.factorial n + 1) 0} := by
    show Nat.ModEq 3 (Nat.factorial 2 + 1) 0
    decide
  have hle := Nat.sInf_le h2
  have hmem := Nat.sInf_mem ⟨2, h2⟩
  generalize sInf {n : ℕ | Nat.ModEq 3 (Nat.factorial n + 1) 0} = m at hle hmem ⊢
  have hm : Nat.ModEq 3 (Nat.factorial m + 1) 0 := hmem
  interval_cases m
  all_goals first
    | rfl
    | exact absurd hm (by decide)
