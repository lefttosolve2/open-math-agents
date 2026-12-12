import Mathlib

/-!
# (ℝ, +) has no proper subgroup of finite index

The question: is there a proper subgroup `H` of `(ℝ, +)` with `[ℝ : H]` finite? No. Stated: every additive subgroup of `ℝ` of finite index is all of `ℝ`. If the index is `n ≠ 0`, then `n·x ∈ H` for every `x` (the quotient has order `n`), and any `y` equals `n·(y/n)`.

Source: https://math.stackexchange.com/questions/103262
-/

namespace OMA.S_mse_103262

theorem main : ∀ H : AddSubgroup ℝ, H.FiniteIndex → H = ⊤ := by
  sorry

end OMA.S_mse_103262
