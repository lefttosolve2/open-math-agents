import Mathlib

/-!
# B ∪ C = B ∪ D does not imply C = D

The question asks whether `A = B ∪ C = B ∪ D` implies `C = D`.
Formalized here for subsets of `ℕ`: the implication fails in general (take `B = C = {0}`, `D = ∅`).

Source: https://math.stackexchange.com/questions/1151403
-/

namespace OMA.S_mse_1151403

theorem main : ¬ ∀ A B C D : Set ℕ, A = B ∪ C → A = B ∪ D → C = D := by
  sorry

end OMA.S_mse_1151403
