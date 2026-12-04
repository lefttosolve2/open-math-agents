import OMAStatements.S_mo_321550

-- Credit: @Oceanswave

/-!
# Proof of MathOverflow 321550

Liouville's theorem states that every bounded entire function `f : ℂ → ℂ` is constant. Converting
the uniform norm bound `∃ C, ∀ z, ‖f z‖ ≤ C` into `Bornology.IsBounded (Set.range f)` via
`isBounded_iff_forall_norm_le`, the result follows from `Differentiable.apply_eq_apply_of_bounded`.
-/

/-- Every bounded entire function `f : ℂ → ℂ` is constant. -/
theorem OMA.solution : type_of% @OMA.S_mo_321550.main := by
  intro f hf ⟨C, hC⟩ z w
  have hb : Bornology.IsBounded (Set.range f) :=
    isBounded_iff_forall_norm_le.mpr ⟨C, by rintro _ ⟨u, rfl⟩; exact hC u⟩
  exact hf.apply_eq_apply_of_bounded hb z w
