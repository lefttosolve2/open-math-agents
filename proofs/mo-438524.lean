import OMAStatements.S_mo_438524

/-!
# Proof for mo-438524: Primitive roots modulo primes

We prove `OMA.S_mo_438524.main` directly from Mathlib's `IsCyclic (ZMod p)ˣ`
for prime `p`.
-/

/-- Full proof of `OMA.S_mo_438524.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_438524.main := by
  intro p hp
  have _ : Fact p.Prime := ⟨hp⟩
  exact IsCyclic.exists_generator
