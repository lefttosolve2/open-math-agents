import OMAStatements.S_mo_462247
import Mathlib

open MeasureTheory
open scoped commutatorElement Matrix

theorem OMA.solution : type_of% @OMA.S_mo_462247.main := by
  intro n
  have h : (n+1) * Nat.choose (2*(n+1)) (n+1) = 2*(2*n+1)*Nat.choose (2*n) n := by
    have := Nat.succ_mul_centralBinom_succ n
    simpa [Nat.centralBinom_eq_two_mul_choose] using this
  refine ⟨h, ?_⟩
  have h2 := congrArg (· ^ 2) h
  rw [mul_pow] at h2
  rw [h2]
  ring
