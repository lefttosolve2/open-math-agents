import Mathlib

/-!
# Connectedness of the sequence space with the sup-metric

Source: https://mathoverflow.net/questions/332191
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

The question asks for a characterisation of connectedness of the space of two-sided sequences
`X^Z` of a compact metric space `(X, d)` under the sup-metric
`D_1(x, y) = sup_{n : Z} d(x_n, y_n)`. The answer proves: `(X^Z, D_1)` is connected if and only
if `X` is connected.

`main` formalises that characterisation for item (1) of the question. The space `X^Z` with the
sup-metric is Mathlib's `ℤ →ᵇ X` (bounded continuous functions from the discrete space `ℤ`,
with the supremum distance; every function `ℤ → X` is bounded and continuous because `X` is
compact and `ℤ` is discrete). Connectedness is `ConnectedSpace` (which includes non-emptiness,
so the statement also covers the empty `X`).
-/

namespace OMA.S_mo_332191

open scoped BoundedContinuousFunction

theorem main : ∀ (X : Type) [MetricSpace X] [CompactSpace X],
    ConnectedSpace (ℤ →ᵇ X) ↔ ConnectedSpace X := by sorry

end OMA.S_mo_332191
