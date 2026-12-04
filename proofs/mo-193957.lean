import OMAStatements.S_mo_193957

theorem OMA.solution : type_of% @OMA.S_mo_193957.main := by
  intro g _ htop
  have hmem (p : Equiv.Perm (Fin 3)) : p ∈ Subgroup.closure ({g} : Set _) := by
    rw [htop]
    exact Subgroup.mem_top p
  obtain ⟨m, hm⟩ := Subgroup.mem_closure_singleton.mp (hmem (Equiv.swap 0 1))
  obtain ⟨n, hn⟩ := Subgroup.mem_closure_singleton.mp (hmem (Equiv.swap 1 2))
  have hcomm := (Commute.zpow_zpow_self g m n).eq
  rw [hm, hn] at hcomm
  have hzero : Equiv.swap (1 : Fin 3) 2 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have h₁₂ : (1 : Fin 3) = 2 := by
    simpa only [Equiv.Perm.mul_apply, hzero, Equiv.swap_apply_left] using
      congrArg (fun p : Equiv.Perm (Fin 3) => p 0) hcomm
  exact (by decide : (1 : Fin 3) ≠ 2) h₁₂
