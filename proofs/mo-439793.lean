import OMAStatements.S_mo_439793

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_439793.main := by
  rintro ⟨A, hA⟩
  have h' : ∀ i j : Fin 4, i ≠ j → A.col i ≠ A.col j ∧ A.col i ≠ 0 := by
    intro i j hij
    have hli := LinearIndependent.pair_iff.mp (hA i j hij)
    constructor
    · intro heq
      have := hli 1 1 (by
        rw [heq, one_smul, ← two_smul (ZMod 2)]
        have : (2 : ZMod 2) = 0 := rfl
        rw [this, zero_smul])
      exact one_ne_zero this.1
    · intro h0
      have := hli 1 0 (by rw [h0]; simp)
      exact one_ne_zero this.1
  clear hA
  revert h'
  revert A
  decide
