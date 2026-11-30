import OMAStatements.S_mo_423839

-- Problem: Identifying the conformal equivalence class of a 2-torus subgroup of the cubical
-- 3-torus (MathOverflow 423839)
-- Credit: @yhay81
-- (K, L, M) = (3, 2, 2), n = (0, 1, -1): a v + b w has first entry -2a and third entry 2b,
-- so a = 0 and 2b = -1, impossible.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423839.main) := by
  intro h
  obtain ⟨a, b, hab⟩ := h 3 2 2 (by decide) (by decide) (by decide) (0, 1, -1) (by decide)
  simp only [Prod.mk.injEq] at hab
  omega
