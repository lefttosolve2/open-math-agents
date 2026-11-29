import Mathlib

/-!
# Sum of multi-index factorials

Source: https://mathoverflow.net/questions/351148

Fix `d ≥ 1`. For `j ∈ ℕ` let `[j]` be the set of multi-indices `α ∈ ℕ^d` with
`α₁ + ⋯ + α_d = j`, and let `α! = α₁! ⋯ α_d!`. The question asks for a good bound on
`∑_{α ∈ [j]} α!` in terms of `j`, for fixed `d` and large `j`. This file states the sharp
asymptotic `∑_{α ∈ [j]} α! ∼ d · j!` as `j → ∞`. The set `[j]` is
`Finset.Nat.antidiagonalTuple d j`.
-/

namespace OMA.S_mo_351148

open Filter Topology

theorem main : ∀ d : ℕ, 0 < d →
    Tendsto (fun j : ℕ => ((∑ α ∈ Finset.Nat.antidiagonalTuple d j,
        ∏ i, (α i).factorial : ℕ) : ℝ) / (d * (j.factorial : ℝ))) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_351148
