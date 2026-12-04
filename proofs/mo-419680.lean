import OMAStatements.S_mo_419680

theorem OMA.solution : type_of% @OMA.S_mo_419680.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact (Equiv.addLeft x).bijective
  · intro x
    apply Function.Injective.bijective_of_finite
    intro k k' h
    have h2 : (2 : ZMod 5) * k = 2 * k' := add_left_cancel h
    have h3 : (3 : ZMod 5) * (2 * k) = 3 * (2 * k') := by rw [h2]
    have e : ∀ t : ZMod 5, (3 : ZMod 5) * (2 * t) = t := by decide
    rwa [e, e] at h3
  · decide
