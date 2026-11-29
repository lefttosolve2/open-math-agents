import Mathlib

/-!
# The VC-dimension of the quadratic residues in a finite field

Source: https://arxiv.org/abs/2210.03789
Credit: @jarrettbranch

The paper studies the VC-dimension of the set `Q` of quadratic residues (nonzero squares) of
`𝔽_q`, as a subset of the additive group, i.e. of the family of translates `{x + Q : x ∈ 𝔽_q}`.
*We conjecture that as `q → ∞`, the squares have the maximum possible VC-dimension, viz.
`(1 + o(1)) log_2 q`* (a lower bound `(1/2 + o(1)) log_2 q` is proved; `log_2 q` is a trivial upper
bound).

Conventions:
* A set `A ⊆ 𝔽_q` is shattered if for every `B ⊆ A` some translate `x + Q` meets `A` exactly in
  `B`; `a ∈ x + Q` means `a - x` is a nonzero square. `q` is odd (finite fields of characteristic
  `≠ 2`), on any type.
* `main` states the nontrivial half of the conjecture: for every `ε > 0`, every large enough such
  field has a shattered set of size `≥ (1 - ε) log_2 q`.
-/

namespace OMA.S_arxiv_2210_03789

/-- `A` is shattered by the translates of the nonzero squares. -/
def Shattered {F : Type} [Field F] (A : Finset F) : Prop :=
  ∀ B ⊆ A, ∃ x : F, ∀ a ∈ A, (a ∈ B ↔ a - x ≠ 0 ∧ IsSquare (a - x))

/-- The conjecture of arXiv:2210.03789 (lower bound). -/
theorem main : ∀ ε : ℝ, 0 < ε → ∃ q₀ : ℕ, ∀ (F : Type) [Field F] [Fintype F],
    ringChar F ≠ 2 → q₀ ≤ Fintype.card F →
    ∃ A : Finset F, Shattered A ∧ (1 - ε) * Real.logb 2 (Fintype.card F) ≤ A.card := by
  sorry

end OMA.S_arxiv_2210_03789
