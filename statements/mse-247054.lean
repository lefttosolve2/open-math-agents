import Mathlib

/-!
# Every proper left ideal lies in a maximal left ideal, without commutativity

The question asks whether every proper ideal of a ring with `1` is contained in a maximal ideal when the
ring is not commutative, since the Zorn's lemma proof never uses commutativity.
Formalized here: for any ring `R` and a proper left ideal `I`, some maximal left ideal contains `I`.

Source: https://math.stackexchange.com/questions/247054
-/

namespace OMA.S_mse_247054

theorem main : ∀ (R : Type) [Ring R] (I : Ideal R), I ≠ ⊤ → ∃ M : Ideal R, M.IsMaximal ∧ I ≤ M := by
  sorry

end OMA.S_mse_247054
