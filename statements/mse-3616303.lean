import Mathlib

/-!
# A sequence in a compact metric space has a convergent subsequence

The question asks for a proof that every bounded sequence in a compact metric space has a convergent subsequence.
Formalized here: for a compact metric space `X` and any sequence `x`, there are `a` and a strictly increasing `φ` with `x ∘ φ → a`.

Source: https://math.stackexchange.com/questions/3616303
-/

namespace OMA.S_mse_3616303

theorem main : ∀ (X : Type) [MetricSpace X] [CompactSpace X] (x : ℕ → X), ∃ a : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds a) := by
  sorry

end OMA.S_mse_3616303
