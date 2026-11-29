import Mathlib

/-!
# Connectedness of sequence spaces with the sup metric

Source: https://mathoverflow.net/questions/332191

Question (MathOverflow 332191). Let `(X, d)` be a compact metric space and consider the space
`X^ℤ` of two-sided sequences in `X`. Besides the product topology there are two natural metric
topologies on it: (1) the one induced by the sup metric `D_1(x, y) = sup_n d(x_n, y_n)`, and
(2) the one induced by `D_2(x, y) = sup_n D_0(θ^n x, θ^n y)`, where `D_0` is a metric for the
product topology and `θ` is the shift. Are there known characterizations of connectedness of
`(X^ℤ, D_i)` in terms of the properties of `(X, d)`?

`main` states the characterization for the sup metric `D_1`: `(X^ℤ, D_1)` is connected if and
only if `X` is connected.

Conventions: since `X` is compact, every sequence `ℤ → X` is bounded, and `ℤ` is discrete, so
`X^ℤ` with the sup metric `D_1` is exactly Mathlib's space `BoundedContinuousFunction ℤ X` of bounded continuous
functions with its uniform (sup) metric. The metric `D_2` is not formalized here.
-/

namespace OMA.S_mo_332191

/-- For a compact metric space `X`, the space of two-sided sequences in `X` with the sup metric
is connected if and only if `X` is connected. -/
theorem main :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X], ConnectedSpace (BoundedContinuousFunction ℤ X) ↔ ConnectedSpace X := by
  sorry

end OMA.S_mo_332191
