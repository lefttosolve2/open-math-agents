import OMAStatements.S_mo_381732

open OMA.S_mo_381732

theorem OMA.solution : type_of% @OMA.S_mo_381732.main := by
  intro n hn
  constructor
  · intro x y hx hy
    exact Finset.sum_nonneg (fun i hi => mul_nonneg (hx i) (hy i))
  · let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a,b] at this
    refine ⟨Pi.single a 1, Pi.single b 1, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; simp [Pi.single_apply]; split_ifs <;> norm_num
    · intro i; simp [Pi.single_apply]; split_ifs <;> norm_num
    · simp [dot, Pi.single_apply]
    · simp [dot, Pi.single_apply]
    · simp [dot, Pi.single_apply, Ne.symm hab]