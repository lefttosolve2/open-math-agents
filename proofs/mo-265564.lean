import OMAStatements.S_mo_265564

-- Credit: @Oceanswave

/-- The ring of integers `NumberField.RingOfIntegers K` of any number field `K` is the
integral closure of the Dedekind domain `ℤ` in the finite separable extension `K / ℚ`,
hence is itself a Dedekind domain via Mathlib's `IsDedekindDomain (𝓞 K)` instance. -/
theorem OMA.solution : type_of% @OMA.S_mo_265564.main := by
  intro _ _ _
  infer_instance
