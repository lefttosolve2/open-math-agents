import OMAStatements.S_mo_125470

-- Proof against a statement another account has sent (pull request 146449); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_125470.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_125470.main := by
  intro G _ _
  constructor
  · intro hc x y
    have := hc (MonoidAlgebra.of ℂ G x) (MonoidAlgebra.of ℂ G y)
    rw [← map_mul, ← map_mul] at this
    exact MonoidAlgebra.of_injective this
  · intro h a b
    rw [MonoidAlgebra.mul_def, MonoidAlgebra.mul_def, Finsupp.sum_comm]
    congr
    ext x r
    congr
    ext y s
    rw [h, mul_comm]
