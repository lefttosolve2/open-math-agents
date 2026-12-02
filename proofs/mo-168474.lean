import OMAStatements.S_mo_168474

theorem OMA.solution : type_of% @OMA.S_mo_168474.main := by
  intro n hn
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi : i0 ≠ i1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [i0, i1] at hv
  refine ⟨fun j => (if j = i0 then (1 : ℤ) else 0) + (if j = i1 then (-1 : ℤ) else 0), ?_, ?_, ?_⟩
  · intro hv
    have h0 := congrFun hv i0
    simp [hi] at h0
  · intro j
    by_cases h0 : j = i0
    · subst h0
      simp [hi]
    · by_cases h1 : j = i1
      · subst h1
        simp [hi.symm]
      · simp [h0, h1]
  · intro _
    simp [Finset.sum_add_distrib]
