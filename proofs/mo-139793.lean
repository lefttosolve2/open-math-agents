import OMAStatements.S_mo_139793

/-!
# mo-139793: twisted conjugation and the norm map `a ↦ a σ(a)`

With `σ² = id`, `σ(u⁻¹ a σu) = σ(u)⁻¹ σ(a) u`, so the product telescopes to `u⁻¹ (a σ(a)) u`.
-/

-- Problem: MathOverflow 139793
-- Credit: @SulkBash

theorem OMA.solution : type_of% @OMA.S_mo_139793.main := by
  intro G _ σ hσ a u
  simp only [map_mul, map_inv, hσ]
  group
