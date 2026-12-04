import OMAStatements.S_mo_78215
import Mathlib

-- Proof against a statement another account has sent (pull request 136207); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_78215.main)`.

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_78215.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [OMA.S_mo_78215.stepMinus, OMA.S_mo_78215.stepPlus, Nat.primeFactors,
      Nat.primeFactorsList_ofNat] <;> decide
