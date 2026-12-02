import OMAStatements.S_mse_4258838
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4258838.main := by
  intro p
  first
    | exact Nat.irreducible_iff_prime
    | exact irreducible_iff_prime
