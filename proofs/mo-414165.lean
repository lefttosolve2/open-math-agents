import OMAStatements.S_mo_414165

/-!
Disproof by evaluation. For `λ = (1)` and degree `d = 3` the two sides of the identity, as defined
in the statement, are `leftCoeff [1] 3 = 41` and `rightCoeff [1] 3 = 0`. (A direct evaluation of
the same definitions also gives, e.g., `43` against `2` for `λ = (2)`, `d = 3`.) The kernel
evaluates both sides.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414165.main) := by
  intro h
  have hp : OMA.S_mo_414165.IsPartition [1] := by
    unfold OMA.S_mo_414165.IsPartition; simp
  have e := h [1] hp 3
  have hl : OMA.S_mo_414165.leftCoeff [1] 3 = 41 := by decide +kernel
  have hr : OMA.S_mo_414165.rightCoeff [1] 3 = 0 := by decide +kernel
  rw [hl, hr] at e
  exact absurd e (by decide)
