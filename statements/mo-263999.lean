import Mathlib

/-!
# A series of squared hypergeometric polynomials, case `u = 1`

The question reports strong numerical support for
`∑_{m ≥ 1} (1/m) · (₂F₁(-m, m; 2; u))² = 1/4 - (1/2) log u` for `0 < u ≤ 1`, and asks for a proof.

Here `₂F₁(-m, m; 2; u) = ∑_{k=0}^{m} ((-m)_k (m)_k / ((2)_k k!)) u^k` is the terminating
hypergeometric polynomial, written out with explicit rising factorials `pochh a k = a (a+1) ... (a+k-1)`.

This file formalizes only the special case `u = 1` of the question's claim (where the right-hand
side is `1/4 - (1/2) log 1`), as an unconditional `HasSum` statement (the series is summed over
`m + 1` for `m ≥ 0`, i.e. over the question's index `m ≥ 1`). The general `0 < u < 1` case is
not formalized.

Source: https://mathoverflow.net/questions/263999
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_263999

/-- Rising factorial `a (a+1) ... (a+k-1)`. -/
def pochh (a : ℝ) (k : ℕ) : ℝ := ∏ i ∈ Finset.range k, (a + i)

/-- The terminating hypergeometric polynomial `₂F₁(-m, m; 2; u)`. -/
noncomputable def F (m : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    pochh (-(m : ℝ)) k * pochh (m : ℝ) k / (pochh 2 k * (k.factorial : ℝ)) * u ^ k

theorem main : HasSum (fun m : ℕ => 1 / ((m : ℝ) + 1) * (F (m + 1) 1) ^ 2)
    (1 / 4 - 1 / 2 * Real.log 1) := by
  sorry

end OMA.S_mo_263999
