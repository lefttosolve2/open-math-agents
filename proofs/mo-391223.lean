import OMAStatements.S_mo_391223
import Mathlib

/-!
Disproof: no single `dlog` works for every base `g > 0`. For `g = 1` the residue `1^n % p^D` is `1`
whatever `n` is, so `dlog p 1 1 D % p^(D-1)` would have to equal both `0 % p^(D-1)` (take `n = 0`)
and `1 % p^(D-1)` (take `n = 1`). With `p = 2`, `D = 2` these are `0` and `1`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391223.main) := by
  rintro ⟨dlog, h⟩
  have h0 := h 2 1 2 0 Nat.prime_two (by norm_num) (by norm_num)
  have h1 := h 2 1 2 1 Nat.prime_two (by norm_num) (by norm_num)
  norm_num at h0 h1
  omega
