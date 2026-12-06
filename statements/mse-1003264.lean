import Mathlib

/-!
# There are sets A, B with 𝒫(A ∪ B) ≠ 𝒫(A) ∪ 𝒫(B)

The question: prove that there exist sets `A, B` with `𝒫(A ∪ B) ≠ 𝒫(A) ∪ 𝒫(B)`. Stated with subsets of `ℕ`: `A = {0}`, `B = {1}`; the set `{0, 1}` is a subset of `A ∪ B` but of neither `A` nor `B`.

Source: https://math.stackexchange.com/questions/1003264
-/

namespace OMA.S_mse_1003264

theorem main : ∃ A B : Set ℕ, (A ∪ B).powerset ≠ A.powerset ∪ B.powerset := by
  sorry

end OMA.S_mse_1003264
