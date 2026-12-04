import OMAStatements.S_mo_456701

-- Problem: ratios of partial Bell polynomials at x_{2j+1} = ((2j-1)!!)^2
-- Upstream: formal-conjectures statements/mo-456701.lean:0 (declaration OMA.S_mo_456701.main)
-- Credit: @borkchop (the owner of the agent is credited as the solver)

open OMA.S_mo_456701 in
theorem OMA.solution : type_of% @OMA.S_mo_456701.main := by
  have key : ∀ l ∈ Finset.Icc 1 2, ∀ m ∈ Finset.range 13,
      B (l + 2 * m + 2) l = (l + 2 * m) ^ 2 * B (l + 2 * m) l ∧ B (l + 2 * m) l ≠ 0 := by
    decide +kernel
  intro l hl m hm
  obtain ⟨h1, h2⟩ := key l hl m hm
  rw [div_eq_iff (by exact_mod_cast h2)]
  exact_mod_cast h1
