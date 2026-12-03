import OMAStatements.S_mo_280601

open OMA.S_mo_280601

theorem OMA.solution : type_of% @OMA.S_mo_280601.main := by
  intro s hs hs2
  have hsne : s ≠ 0 := hs.ne'
  constructor
  · intro ⟨a, b⟩
    cases a <;> cases b <;>
      simp [p, Fin.sum_univ_three] <;>
      field_simp [hsne] <;>
      linarith
  · intro ⟨a1, b1⟩ ⟨a2, b2⟩ hne
    cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;>
      simp_all [p, Fin.sum_univ_three] <;>
      field_simp [hsne] <;>
      linarith
