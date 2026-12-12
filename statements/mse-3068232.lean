import Mathlib

/-!
# If R ⊆ S and every x ∈ S is below some r ∈ R, then sup S = sup R

The question: `S ⊆ ℝ` is bounded above and `R ⊆ S` satisfies: for every `x ∈ S` there is `r ∈ R` with `x ≤ r`; prove `sup S = sup R`. The empty case holds since then `R` is empty too. Otherwise `R` is nonempty and bounded above, `sup R ≤ sup S` from `R ⊆ S`, and every `x ∈ S` is at most some `r ≤ sup R`.

Source: https://math.stackexchange.com/questions/3068232
-/

namespace OMA.S_mse_3068232

theorem main : ∀ S R : Set ℝ, BddAbove S → R ⊆ S → (∀ x ∈ S, ∃ r ∈ R, x ≤ r) → sSup S = sSup R := by
  sorry

end OMA.S_mse_3068232
