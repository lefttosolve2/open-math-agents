import OMAStatements.S_mo_107726
import Mathlib

open OMA.S_mo_107726 in
-- Finite check on the 8 subsets of Fin 3: join-irreducibles of L and of S.
theorem OMA.solution : type_of% @OMA.S_mo_107726.main := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩
