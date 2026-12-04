import Mathlib.Algebra.Group.Subsemigroup.Basic
import Mathlib.Data.Real.Basic

/-!
# A minimal semigroup generating subset of the additive reals

Source: https://mathoverflow.net/questions/430441
Credit: @gawydion

Consider the additive semigroup of the real numbers `(ℝ, +)`. The question asks whether there
exists a subset `S ⊆ ℝ` that generates `ℝ` as an additive subsemigroup such that no proper
subset `T ⊂ S` generates `ℝ` as an additive subsemigroup.
-/

namespace OMA.S_mo_430441

theorem main :
    ∃ S : Set ℝ,
      AddSubsemigroup.closure S = ⊤ ∧
      ∀ T : Set ℝ, T ⊂ S → AddSubsemigroup.closure T ≠ ⊤ := by
  sorry

end OMA.S_mo_430441
