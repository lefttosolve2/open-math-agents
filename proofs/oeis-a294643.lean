import OMAStatements.S_oeis_a294643
open OMA.S_oeis_a294643
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a294643.main) := fun h => by
  obtain ⟨k, hk⟩ := h 0 le_rfl
  rw [Function.iterate_fixed (by decide) k] at hk
  exact absurd hk (by decide)
