import OMAStatements.S_mo_381732

open OMA.S_mo_381732

theorem OMA.solution : type_of% @OMA.S_mo_381732.main := by
  intro n hn
  constructor
  · intro x y hx hy
    unfold dot
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hy i)
  · let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by
      intro h
      have := congrArg Fin.val h
      simp [i0, i1] at this
    refine ⟨fun i => if i = i0 then 1 else 0, fun i => if i = i1 then 1 else 0,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro i; dsimp only; split_ifs <;> norm_num
    · intro i; dsimp only; split_ifs <;> norm_num
    · unfold dot
      rw [Finset.sum_eq_single i0] <;> simp
    · unfold dot
      rw [Finset.sum_eq_single i1] <;> simp
    · unfold dot
      apply Finset.sum_eq_zero
      intro i _
      by_cases h : i = i0
      · subst h; simp [h01]
      · simp [h]
