import OMAStatements.S_mo_291061

-- Problem: pointwise join of lattice homomorphisms (MathOverflow 291061)
-- Upstream: formal-conjectures statements/mo-291061.lean (declaration OMA.S_mo_291061.main)
-- Credit: @yhay81
-- Counterexample: the two projections Bool × Bool → Bool; their pointwise join is `or`,
-- which does not preserve the meet of (true, false) and (false, true).

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291061.main) := by
  intro h
  obtain ⟨k, hk⟩ := h (Bool × Bool) Bool (LatticeHom.fst) (LatticeHom.snd)
  have h1 : k ((true, false) ⊓ (false, true)) = k (true, false) ⊓ k (false, true) :=
    k.map_inf' _ _
  rw [hk, hk, hk] at h1
  simp at h1
