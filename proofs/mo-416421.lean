import OMAStatements.S_mo_416421
import Mathlib

/-!
# The first three Newton-type relations between complete and power sums in two variables

Polynomial identities.
-/

open OMA.S_mo_416421 in
theorem OMA.solution : type_of% @OMA.S_mo_416421.main := by
  intro x y
  unfold h₁ h₂ h₃ p₁ p₂ p₃
  refine ⟨rfl, by ring, by ring⟩
