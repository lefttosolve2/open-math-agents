import OMAStatements.S_mo_181767

-- Problem: the Clebsch graph as a Cayley graph of (Z/2)^4 (MathOverflow 181767)
-- Proof: a finite check of all four conditions by kernel computation.

open OMA.S_mo_181767 in
theorem OMA.solution : type_of% @OMA.S_mo_181767.main := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro v
    revert v
    decide +kernel
  · intro v w
    revert v w
    decide +kernel
  · intro v w
    revert v w
    decide +kernel
