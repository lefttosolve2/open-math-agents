import OMAStatements.S_mo_195905

-- Problem: mo-195905, is every planar point set the projection of a neighborly 4-polytope
-- Upstream: statements/mo-195905.lean (declaration OMA.S_mo_195905.main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
-- This file REFUTES the target (OMA.disproof). No sorry, no axiom, no native_decide.
--
-- Status of the mathematics: the statement is false in the way it is written, for a simple
-- reason: it allows collinear points. The five points (i, 0), i = 0, ..., 4, lie on a line, so
-- every lift (i, 0, z, w) lies in the hyperplane of points whose second coordinate vanishes, and
-- the lifted points cannot affinely span the four-dimensional space. This says nothing about
-- point sets in general position, which is the interesting case of MathOverflow question 195905.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195905.main) := fun h => by
  obtain ⟨z, w, e, _⟩ := h 5 (fun i => (i, 0)) le_rfl fun i j q => Fin.ext (by simpa using q)
  have a : ⊤ ≤ (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).ker.toAffineSubspace :=
    e ▸ affineSpan_le.2 (by rintro _ ⟨i, rfl⟩; simp [OMA.S_mo_195905.lift])
  simpa using a (AffineSubspace.mem_top ℝ _ 1)
