import OMAStatements.S_mo_321864
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_321864.main := by
  haveI := Fact.mk Nat.prime_three
  refine ⟨by decide +kernel, by decide +kernel, orderOf_eq_prime (by decide +kernel) (by decide +kernel)⟩
