import Mathlib

/-!
# Termwise conversion of the gamma series to the hypergeometric series

Source: https://mathoverflow.net/questions/132269
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The question rewrites a gamma series as a multiple of the hypergeometric
series at argument −1. We verify this conversion term by term. The
gamma-series index is shifted from n ≥ 1 to j ≥ 0. The hypergeometric
terms begin at one and use the successive ratio for parameters
(1, 1, 9/4; 2, 2) at argument −1.
-/

namespace OMA.S_mo_132269

noncomputable def gammaTerm (j : ℕ) : ℝ :=
  (-1)^(j+1) * Real.Gamma ((j : ℝ)+9/4) /
    (((j : ℝ)+1)^2 * Real.Gamma ((j : ℝ)+1))

noncomputable def hyperTerm : ℕ → ℝ
  | 0 => 1
  | j+1 => hyperTerm j * (-(((j : ℝ)+1)*(j+9/4))/((j+2)^2))

theorem main : ∀ j : ℕ, gammaTerm j = -(5/16) * Real.Gamma (1/4) * hyperTerm j := by
  sorry

end OMA.S_mo_132269