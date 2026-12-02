import OMAStatements.S_mo_44466
import Mathlib

/-!
Proof of mo-44466: Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`) applied to
`n = 10^(10^100) ≠ 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_44466.main :=
  Nat.exists_prime_lt_and_le_two_mul _ (pow_ne_zero _ (by norm_num))
