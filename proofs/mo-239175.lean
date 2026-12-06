import OMAStatements.S_mo_239175
import Mathlib

/-!
# Proof of MO 239175: Non-unique factorization example in `ℕ[X]`

The three polynomial identities hold by `ring`, and `X^4 + X^2 + 1 ≠ X^3 + 1` since their
`X^4` coefficients are `1` and `0`.
-/

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_239175.main := by
  refine ⟨by ring, by ring, by ring, ?_⟩
  intro h
  have h4 := congrArg (fun p : ℕ[X] => p.coeff 4) h
  simp [coeff_X_pow] at h4
