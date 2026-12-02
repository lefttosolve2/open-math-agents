import OMAStatements.S_mo_243022

/-!
Counterexample: the multiplicative monoid of `ZMod 2`, where `1` acts as the identity and `0`
acts as the constant map to `1`. This is a unital monoid action of the monoid on itself that is
compatible and consistent, but co-compatibility fails at `f = g = h = 0`:
`0(0 * 0) = 1` while `0(0)(0) * 0(0) = 1(0) * 1 = 0`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243022.main) := by
  intro h
  have := h (ZMod 2) (fun g f => if g = 0 then 1 else f) (by decide) (by decide) 0 0 0
  revert this
  decide
