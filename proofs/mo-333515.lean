import OMAStatements.S_mo_333515

open OMA.S_mo_333515

theorem OMA.solution : type_of% @OMA.S_mo_333515.main := by
  intro R _ _ φ x
  constructor
  · intro hx
    have hφ : ∀ y : R, Irreducible y → Irreducible ((φ : R → R) y) := by
      intro y hy
      exact (MulEquiv.irreducible_iff φ.toMulEquiv).2 hy
    intro n
    induction n with
    | zero =>
        simpa using hx
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hφ ((φ : R → R)^[n] x) ih
  · intro h
    simpa using h 0
