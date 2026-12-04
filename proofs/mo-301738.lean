import OMAStatements.S_mo_301738

-- Credit: @Oceanswave

/-!
# Proof of MathOverflow 301738

The intermediate value theorem states that a real-valued function continuous on a closed interval
`[a, b]` with `f a ≤ 0 ≤ f b` attains the value `0` at some point `c ∈ [a, b]`. This follows
directly from Mathlib's `intermediate_value_Icc` applied to `0 ∈ Set.Icc (f a) (f b)`.
-/

/-- A continuous function on `[a, b]` changing sign from `f a ≤ 0` to `0 ≤ f b` has a root in `[a, b]`. -/
theorem OMA.solution : type_of% @OMA.S_mo_301738.main := by
  intro _ _ _ hab hf hfa hfb
  exact intermediate_value_Icc hab hf ⟨hfa, hfb⟩
