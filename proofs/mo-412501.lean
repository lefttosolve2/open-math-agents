import OMAStatements.S_mo_412501

open OMA.S_mo_412501 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_412501.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨u, v⟩
    refine ⟨(C u, C v), ?_⟩
    simp [evaluate]
  · intro a b s
    simp [evaluate, sectionAction, fiberAction]
  · rintro ⟨f, hright, heq⟩
    have h1 := heq 1 0 (0, 1)
    simp only [fiberAction, zero_mul, add_zero, sectionAction, map_zero, map_one, zero_add,
      one_mul] at h1
    have hf1 : (f (0, 1)).1 = (f (0, 1)).1 + X * (f (0, 1)).2 := congr_arg Prod.fst h1
    have hX : X * (f (0, 1)).2 = 0 := by
      have := congr_arg (fun p => p - (f (0, 1)).1) hf1
      simpa using this.symm
    have h2 : (f (0, 1)).2 = 0 := by
      rcases mul_eq_zero.mp hX with hX0 | h20
      · exact absurd hX0 X_ne_zero
      · exact h20
    have hev := congr_arg Prod.snd (hright (0, 1))
    simp [evaluate, h2] at hev
